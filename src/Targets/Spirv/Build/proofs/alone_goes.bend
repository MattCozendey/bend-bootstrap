# A lane alone: a turn of Flow that ends, from one call to the next
# =================================================================
#
# As run_goes.bend of ../../../../Compiler/Select/proofs

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/run_says.bend as Rs
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ./alone_says.bend as Rq
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae

# the run r of n steps ends as Flow does, with e
def Goes(+x: As.Lone, +e: Fl.Step, +n: Nat, +u: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, Rg.Bound(As.fixed(x), u, e))), Gc.Alt(Ds.Ends.full(As.fixed(x), r), Rq.Final(x, e, r)))

# where memory is counted, each call asks for what is known
def asks(z: As.Lone, +w: Nat, lim: Rg.Lim.room(As.fixed(z), w), fi: As.fine(z), +c: Ss.Call, few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w))) -> As.asks(z, c):
  match z lim fi:
    case As.Lone{Ss.Fix{+y, Gc.Lim.none{}, +max, +st, +ps}, _, _, _} _ _:
      Unit{}
    case As.Lone{Ss.Fix{+y, Gc.Lim.most{+l, +k}, +max, +st, +ps}, _, _, _} +li Tuple{_, Tuple{_, Tuple{_, fw}}}:
      (Rg.asks(Ss.Fix{y, Gc.Lim.most{l, k}, max, st, ps}, w, li, c, few), (fw, {==}))

# From one call to the next
# -------------------------

# n steps, of which p are left
def goes.up(+x: As.Lone, +e: Fl.Step, +n: Nat, +p: Nat, +u: Nat, +u2: Nat, +r: Nt.Res, +less: Gc.Lt(u2, u), +le: Gc.Le(n, Nat.add(3n, p)), h: Goes(x, e, p, u2, r)) -> Goes(x, e, n, u, r):
  match h:
    case Inl{Tuple{more, few}}:
      Inl{(more, K.le.lt(n, Rg.Bound(As.fixed(x), u, e), L.lin([n, p, u, u2, Rg.Last(As.fixed(x), e)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, [L.F{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}],
        (le, (K.lt.le(p, Rg.Bound(As.fixed(x), u2, e), few), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), Unit{}))))), {==})))}
    case Inr{g}:
      Inr{g}

def goes.eq(-x: As.Lone, -e: Fl.Step, -e2: Fl.Step, -n: Nat, -u: Nat, -r: Nt.Res, q: {e == e2 : Fl.Step}, h: Goes(x, e, n, u, r)) -> Goes(x, e2, n, u, r):
  %q : Goes(x, _, n, u, r)
  h

# a call that is made: r is the run of the function
def goes.made(+x: As.Lone, +w: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, +j: Nat, +p: Nat, +r: Nt.Res, less: Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)), over: {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w), few: Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)), mk: As.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)), e) : Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), _)
      ih(d, j, p, o2, ws2, h2, less, over, ww, few, good2, live2, all2, names2, suits2)

# the state s calls d: j steps are left
def next.at(+x: As.Lone, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, +i: Nat, +s: Fl.State, +d: Ss.Call, +p: Nat, +g: {Fl.State.step(As.bs(x), s) == Ss.Call.step(As.bs(x), d) : Fl.Step}, le: Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), +n3: Gc.Le(n, Nat.add(3n, p)), mk: As.Is.call(x, d, p, r),
  +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, +j: Nat, +q: {m == Nat.add(i, 1n+j) : Nat}, +eq: {Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)) == Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)) : Fl.Step}, in: Rf.Within(w, j, As.bs(x), s), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r):
  match in:
    case Tuple{a, b}:
      goes.eq(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r, eq, goes.up(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), n, p, Rg.Need(c, m), Rg.Need(d, j), r, Rg.less.next(c, d, m, i, j, q), n3,
        goes.made(x, w, c, m, d, j, p, r, Rg.less.next(c, d, m, i, j, q), (%Equal.sym(Fl.Step, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), eq) : {Rs.Over.is(_) == True{} : Bool}; over), (%g : Gc.Le(Fs.Run.words(j, As.bs(x), _), w); b), Rg.few.next(w, d, Fs.State.words(s), le, a), mk, ih)))

def next.left(+x: As.Lone, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, +i: Nat, +s: Fl.State, +d: Ss.Call, +p: Nat, +e: {Fl.State.run(i, As.bs(x), Ss.Call.step(As.bs(x), c)) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(As.bs(x), s) == Ss.Call.step(As.bs(x), d) : Fl.Step}, le: Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), +n3: Gc.Le(n, Nat.add(3n, p)), mk: As.Is.call(x, d, p, r),
  +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), h: Rf.Left(m, i, As.bs(x), Ss.Call.step(As.bs(x), c), Ss.Call.step(As.bs(x), d)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r):
  match h:
    case Tuple{+j, Tuple{+q, +eq}}:
      next.at(x, w, c, m, n, r, i, s, d, p, g, le, n3, mk, over, j, q, eq, Rg.rest.words(As.fixed(x), w, m, i, j, Ss.Call.step(As.bs(x), c), s, e, q, ww), ih)

def goes.next(+x: As.Lone, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: As.Round.next(x, 3n, n, Ss.Call.step(As.bs(x), c), r), +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{Tuple{+e, _}, Tuple{+g, Tuple{_, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}}}:
      next.left(x, w, c, m, n, r, i, s, d, p, e, g, le, n3, mk, over, ww, Rf.left(m, i, As.bs(x), Ss.Call.step(As.bs(x), c), s, Ss.Call.step(As.bs(x), d), e, g, Rg.next.not(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), over)), ih)

def goes.pass(+x: As.Lone, +w: Nat, +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: As.Round.pass(x, 3n, n, c, r), +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r):
  match h:
    case Tuple{+d, Tuple{+p, Tuple{+e, Tuple{_, Tuple{+lt, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}:
      %Equal.sym(Fl.Step, Ss.Call.step(As.bs(x), c), Ss.Call.step(As.bs(x), d), e) : Goes(x, Fl.State.run(m, As.bs(x), _), n, Rg.Need(c, m), r)
      goes.up(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), d)), n, p, Rg.Need(c, m), Rg.Need(d, m), r, Rg.less.pass(c, d, m, lt), n3,
        goes.made(x, w, c, m, d, m, p, r, Rg.less.pass(c, d, m, lt), (%e : {Rs.Over.is(Fl.State.run(m, As.bs(x), _)) == True{} : Bool}; over), (%e : Gc.Le(Fs.Run.words(m, As.bs(x), _), w); ww), Rg.few.pass(w, c, d, lt, le, few), mk, ih))

# LAW: a round
def goes.round(+x: As.Lone, +w: Nat, +lim: Rg.Lim.room(As.fixed(x), w), +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: As.Round(x, Nat.add(3n, Gc.Steps(As.max(x))), 3n, n, c, r), +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r):
  match h:
    case Inl{Tuple{+i, e}}:
      K.ff(Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), r), (%Rg.same.end(As.fixed(x), m, i, Ss.Call.step(As.bs(x), c), Fl.Step.wrong{}, e, {==}, over) : {Rs.Over.is(_) == True{} : Bool}; over))
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{(%Equal.sym(Fl.Step, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), Fl.Step.stuck{}, Rg.same.end(As.fixed(x), m, i, Ss.Call.step(As.bs(x), c), Fl.Step.stuck{}, e, {==}, over)) : Rq.Final(x, _, r); g)}}
    case Inr{Inr{Inl{Tuple{more, lt}}}}:
      Inl{(more, K.lt.le.lt(n, Nat.add(3n, Gc.Steps(As.max(x))), Rg.Bound(As.fixed(x), Rg.Need(c, m), Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))), lt, Rg.last.more(As.fixed(x), Rg.Need(c, m), Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)))))}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inl{Rg.goes.full(As.fixed(x), w, lim, m, Ss.Call.step(As.bs(x), c), r, g, over, ww)}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      goes.next(x, w, c, m, n, r, g, over, ww, ih)
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      goes.pass(x, w, c, m, n, r, g, over, ww, few, ih)

def last.of(+x: As.Lone, +n: Nat, +u: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(As.max(x), v), n, r), Gc.Alt(Ds.Ends.full(As.fixed(x), r), Ae.Ended(x, Fs.Val.turn(v), r)))) -> Goes(x, Fl.Step.done{v}, n, u, r):
  match h:
    case Inl{Tuple{more, lt}}:
      Inl{(more, K.lt.le.lt(n, Ds.Done.steps(As.max(x), v), Rg.Bound(As.fixed(x), u, Fl.Step.done{v}), lt, Rg.last.done(As.fixed(x), u, v)))}
    case Inr{g}:
      Inr{g}

# LAW: the last call
def goes.last(+x: As.Lone, +m: Nat, +n: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(As.max(x), v), n, r), Gc.Alt(Ds.Ends.full(As.fixed(x), r), Ae.Ended(x, Fs.Val.turn(v), r)))) -> Goes(x, Fl.State.run(m, As.bs(x), Fl.Step.done{v}), n, Rg.Need(Ss.Call.done{v}, m), r):
  %Equal.sym(Fl.Step, Fl.State.run(m, As.bs(x), Fl.Step.done{v}), Fl.Step.done{v}, Rf.run.end(m, As.bs(x), Fl.Step.done{v}, {==})) : Goes(x, _, n, Rg.Need(Ss.Call.done{v}, m), r)
  last.of(x, n, Rg.Need(Ss.Call.done{v}, m), v, r, h)
