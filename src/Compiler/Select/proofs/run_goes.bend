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
import ../../../Shared/proofs/lin.bend as L
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./sim_round.bend as Rd
import ./done_spec.bend as Ds
import ./run_flow.bend as Rf
import ./run_says.bend as Rs
import ../../../Shared/proofs/split.bend as By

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

def rank.two(c: Ss.Call) -> Gc.Le(Rd.Call.rank(c), 2n):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{+v, _}:
      match v:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{_, _}:
          {==}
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

def find.room(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> Gc.Le(Ss.Find.room(Fl.Block.find(bs, f)), Fs.Blocks.room(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      By.bool(Fl.Block.is_at(b, f), hit => Gc.Le(Ss.Find.room(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f))), Nat.max(Fs.Block.room(b), Fs.Blocks.room(rest))), Rf.max.l(Fs.Block.room(b), Fs.Blocks.room(rest)), K.le.trans(Ss.Find.room(Fl.Block.find(rest, f)), Fs.Blocks.room(rest), Nat.max(Fs.Block.room(b), Fs.Blocks.room(rest)), find.room(rest, f), Rf.max.r(Fs.Block.room(b), Fs.Blocks.room(rest))))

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
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      Unit{}
    case Ss.Fix{_, Gc.Lim.most{+l, +k}, _, +st, +ps} Tuple{le, Tuple{room, _}}:
      (K.le.trans(Rd.Call.words(c), Load(c), l, K.le.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n)), K.le.trans(Load(c), Nat.add(36n, w), l, few, le)),
        K.le.trans(Ss.Call.room(Fs.Prog.blocks(Fs.Prog{st, ps}), c), Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k, call.room(c, Fs.Prog.blocks(Fs.Prog{st, ps})), room))

# From one call to the next
# -------------------------

# n steps, of which p are left
def goes.up(+x: Ss.Fix, +e: Fl.Step, +n: Nat, +p: Nat, +u: Nat, +u2: Nat, +r: Nt.Res, +less: Gc.Lt(u2, u), +le: Gc.Le(n, Nat.add(3n, p)), h: Goes(x, e, p, u2, r)) -> Goes(x, e, n, u, r):
  match h:
    case Inl{Tuple{more, few}}:
      Inl{(more, K.le.lt(n, Bound(x, u, e), L.le([n, p, u, u2, Last(x, e)], [L.F{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, (le, (K.lt.le(p, Bound(x, u2, e), few), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), {==}))))))))}
    case Inr{_}:
      h

# a call that is made: r is the run of the function
def goes.made(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, +j: Nat, +p: Nat, +r: Nt.Res, less: Gc.Lt(Need(d, j), Need(c, m)), over: {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool}, ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w), few: Gc.Le(Load(d), Nat.add(36n, w)), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(36n, w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)), e) : Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), _)
      ih(d, j, p, o2, ws2, h2, less, over, ww, few, good2, live2, all2, names2, suits2)

def next.not(e: Fl.Step, h: {Rs.Over.is(e) == True{} : Bool}) -> {Rf.is_next(e) == False{} : Bool}:
  match e:
    case Fl.Step.next{_}:
      K.ff({Rf.is_next(e) == False{} : Bool}, h)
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
  K.le.lt(Need(d, j), Need(c, Nat.add(i, 1n+j)), L.le([Rd.Call.rank(c), Rd.Call.rank(d), i, j], [L.F{L.V{1n}, L.C{2n}}], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.P{L.V{0n}, L.P{L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}, L.P{L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}, L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}}}}, (rank.two(d), {==})))

def few.next(+w: Nat, +d: Ss.Call, +s: Nat, le: Gc.Le(Rd.Call.words(d), 2n+s), g: Gc.Le(s, w)) -> Gc.Le(Load(d), Nat.add(36n, w)):
  L.le([Rd.Call.words(d), Nat.mul(Rd.Call.rank(d), 17n), s, w], [L.F{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{1n}, L.C{34n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{36n}, L.V{3n}}, (le, (g, (mul.le(Rd.Call.rank(d), 2n, rank.two(d)), {==}))))

def rest.words(+x: Ss.Fix, +w: Nat, +m: Nat, +i: Nat, +j: Nat, +t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, +q: {m == Nat.add(i, 1n+j) : Nat}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w)) -> Rf.Within(w, j, Ss.Fix.bs(x), s):
  {\{Tuple: l => g => (K.le.trans(Fs.State.words(s), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, l, (%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww)), K.le.trans(Fs.Run.words(j, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), s)), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, g, (%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww))); \{}} : @h2: Rf.Within(Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), j, Ss.Fix.bs(x), s) -> Rf.Within(w, j, Ss.Fix.bs(x), s)}(Rf.within(i, j, Ss.Fix.bs(x), t, s, e))

# Flow is where it was
# --------------------

def less.pass(+c: Ss.Call, +d: Ss.Call, +m: Nat, lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c))) -> Gc.Lt(Need(d, m), Need(c, m)):
  K.le.lt(Need(d, m), Need(c, m), L.le([Rd.Call.rank(c), Rd.Call.rank(d), m], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}}, L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}, (K.lt.le(Rd.Call.rank(d), Rd.Call.rank(c), lt), {==})))

# Flow cannot end in two ways
def same.end(+x: Ss.Fix, +m: Nat, +i: Nat, +t: Fl.Step, +u: Fl.Step, +e: {Fl.State.run(i, Ss.Fix.bs(x), t) == u : Fl.Step}, no: {Rf.is_next(u) == False{} : Bool}, over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), t)) == True{} : Bool}) -> {Fl.State.run(m, Ss.Fix.bs(x), t) == u : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), t), Fl.State.run(i, Ss.Fix.bs(x), t), u, Rf.run.same(m, i, Ss.Fix.bs(x), t, next.not(Fl.State.run(m, Ss.Fix.bs(x), t), over), (%Equal.sym(Fl.Step, Fl.State.run(i, Ss.Fix.bs(x), t), u, e) : {Rf.is_next(_) == False{} : Bool}; no)), e)

def full.of(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +s: Fl.State, +le: Gc.Le(Fs.State.words(s), w), h: Ss.Is.large(s)) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}:
  match x lim:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      {==}
    case Ss.Fix{_, Gc.Lim.most{_, _}, _, _, _} Tuple{_, Tuple{_, fits}}:
      Empty.absurd({Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, {\{Tuple: +k => \{Tuple: no => +g => K.ft(Empty, (%Sg.fits.less(k, w, K.le.trans(k, Fs.State.words(s), w, g, le), fits) : {_ == False{} : Bool}; no)); \{}}; \{}} : @h2: Ss.Is.large(s) -> Empty}(h))

# LAW: a round
def goes.round(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, r), +over: {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Load(c), Nat.add(36n, w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(36n, w)) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Goes(x, Fl.State.run(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), p, Need(d, j), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r):
  match h:
    case Inl{Tuple{+i, e}}:
      K.ff(Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r), (%same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e, {==}, over) : {Rs.Over.is(_) == True{} : Bool}; over))
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{(%Equal.sym(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), Fl.Step.stuck{}, same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.stuck{}, e, {==}, over)) : Rs.Final(x, _, r); g)}}
    case Inr{Inr{Inl{Tuple{more, lt}}}}:
      Inl{(more, K.lt.le.lt(n, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Bound(x, Need(c, m), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c))), lt, {\{Fl.Step.done: +v => L.le([Need(c, m), Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Ds.Done.steps(Ss.Fix.max(x), v)], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, {==}); \{Fl.Step.next: _ => L.le([Need(c, m), Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, {==}); \{Fl.Step.stuck: L.le([Need(c, m), Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, {==}); \{Fl.Step.wrong: L.le([Need(c, m), Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, {==}); \{}}}}} : @e4: Fl.Step -> Gc.Le(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Bound(x, Need(c, m), e4))}(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)))))}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inl{{\{Tuple: g3 => \{Inl: none => (g3, none); \{Inr: \{Tuple: +i3 => \{Tuple: +u => \{Tuple: +e5 => lg => (g3, {\{Tuple: +j3 => \{Tuple: q2 => _ => {\{Tuple: +a2 => _ => full.of(x, w, lim, u, a2, lg); \{}} : @in22: Rf.Within(w, j3, Ss.Fix.bs(x), u) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}}(rest.words(x, w, m, i3, j3, Ss.Call.step(Ss.Fix.bs(x), c), u, e5, q2, ww)); \{}}; \{}} : @h22: Rf.Left(m, i3, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), Fl.State.step(Ss.Fix.bs(x), u)) -> {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}}(Rf.left(m, i3, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), u, Fl.State.step(Ss.Fix.bs(x), u), e5, {==}, next.not(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), over)))); \{}}; \{}}; \{}}; \{}}}; \{}} : @h4: Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r) -> Ds.Ends.full(x, r)}(g)}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      match g:
        case Tuple{+i2, Tuple{+s, Tuple{+d2, Tuple{+p2, Tuple{+e2, Tuple{+g2, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}}:
          {\{Tuple: +j2 => \{Tuple: +q => +eq => {\{Tuple: a => b => (%eq : Goes(x, _, n, Need(c, m), r); goes.up(x, Fl.State.run(j2, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d2)), n, p2, Need(c, m), Need(d2, j2), r, less.next(c, d2, m, i2, j2, q), n3, goes.made(x, w, c, m, d2, j2, p2, r, less.next(c, d2, m, i2, j2, q), (%Equal.sym(Fl.Step, Fl.State.run(j2, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d2)), Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), eq) : {Rs.Over.is(_) == True{} : Bool}; over), (%g2 : Gc.Le(Fs.Run.words(j2, Ss.Fix.bs(x), _), w); b), few.next(w, d2, Fs.State.words(s), le, a), mk, ih))); \{}} : @in2: Rf.Within(w, j2, Ss.Fix.bs(x), s) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r)}(rest.words(x, w, m, i2, j2, Ss.Call.step(Ss.Fix.bs(x), c), s, e2, q, ww)); \{}}; \{}} : @h3: Rf.Left(m, i2, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d2)) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), n, Need(c, m), r)}(Rf.left(m, i2, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, Ss.Call.step(Ss.Fix.bs(x), d2), e2, g2, next.not(Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), over)))
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      match g:
        case Tuple{+d3, Tuple{+p3, Tuple{+e3, Tuple{+lt2, Tuple{le2, Tuple{Tuple{_, n32}, mk2}}}}}}:
          %Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d3), e3) : Goes(x, Fl.State.run(m, Ss.Fix.bs(x), _), n, Need(c, m), r)
          goes.up(x, Fl.State.run(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d3)), n, p3, Need(c, m), Need(d3, m), r, less.pass(c, d3, m, lt2), n32,
            goes.made(x, w, c, m, d3, m, p3, r, less.pass(c, d3, m, lt2), (%e3 : {Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), _)) == True{} : Bool}; over), (%e3 : Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), _), w); ww), L.le([Rd.Call.words(d3), Nat.mul(Rd.Call.rank(d3), 17n), Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n), w], [L.F{L.V{0n}, L.P{L.C{17n}, L.V{2n}}}, L.F{L.P{L.C{17n}, L.V{1n}}, L.V{3n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.P{L.C{36n}, L.V{4n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{36n}, L.V{4n}}, (le2, (mul.le(1n+Rd.Call.rank(d3), Rd.Call.rank(c), K.lt.le(Rd.Call.rank(d3), Rd.Call.rank(c), lt2)), (few, {==})))), mk2, ih))

# LAW: the last call
def goes.last(+x: Ss.Fix, +m: Nat, +n: Nat, +v: Fl.Val, +r: Nt.Res, h: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))) -> Goes(x, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.done{v}), n, Need(Ss.Call.done{v}, m), r):
  %Equal.sym(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.done{v}), Fl.Step.done{v}, Rf.run.end(m, Ss.Fix.bs(x), Fl.Step.done{v}, {==})) : Goes(x, _, n, Need(Ss.Call.done{v}, m), r)
  {\{Inl: \{Tuple: more => lt => Inl{(more, K.lt.le.lt(n, Ds.Done.steps(Ss.Fix.max(x), v), Bound(x, Need(Ss.Call.done{v}, m), Fl.Step.done{v}), lt, L.le([Need(Ss.Call.done{v}, m), Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Ds.Done.steps(Ss.Fix.max(x), v)], Nil{}, L.V{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, {==})))}; \{}}; \{Inr: +w1832 => Inr{w1832}; \{}}} : @h2: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r))) -> Goes(x, Fl.Step.done{v}, n, Need(Ss.Call.done{v}, m), r)}(h)
