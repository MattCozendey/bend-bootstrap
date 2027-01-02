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
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/limits.bend as Slimits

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
      Nat.add(Ss.add.max2(x), Ds.Done.steps(Ss.Fix.max(x), v))
    case _:
      Ss.add.max2(x)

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
      Gc.And(Gc.Le(Nat.add(36n, w), l), Gc.And(Gc.Le(Room(Fs.Prog.blocks(Fs.Prog{st, ps})), k), K.Yes(Nt.Nat.fits(w))))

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
      By.bool(Fl.Block.is_at(b, f), hit => Gc.Le(Ss.Find.room(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f))), Nat.max(Fs.Block.room(b), Fs.Blocks.room(rest))), A.max.l(Fs.Block.room(b), Fs.Blocks.room(rest)), K.le.trans(Ss.Find.room(Fl.Block.find(rest, f)), Fs.Blocks.room(rest), Nat.max(Fs.Block.room(b), Fs.Blocks.room(rest)), find.room(rest, f), A.max.r(Fs.Block.room(b), Fs.Blocks.room(rest))))

def call.room(c: Ss.Call, +bs: List<&2, Fl.Block>) -> Gc.Le(Ss.Call.room(bs, c), Room(bs)):
  match c:
    case Ss.Call.done{_}:
      K.le.of_zero(Room(bs))
    case Ss.Call.block{+f, _, _, _}:
      K.le.trans(Ss.Find.room(Fl.Block.find(bs, f)), Fs.Blocks.room(bs), Room(bs), find.room(bs, f), A.max.r(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))
    case Ss.Call.eval{_, _}:
      A.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs))
    case Ss.Call.apply{_, _, _, _}:
      K.le.trans(3n, Nat.add(3n, Fl.Split.room()), Room(bs), {==}, A.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))
    case Ss.Call.call{_, _, _, _, _}:
      K.le.trans(3n, Nat.add(3n, Fl.Split.room()), Room(bs), {==}, A.max.l(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(bs)))

# LAW: what each call asks for is known
def asks(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +c: Ss.Call, few: Gc.Le(Load(c), Nat.add(36n, w))) -> Ss.Call.asks(x, c):
  match x lim:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      Unit{}
    case Ss.Fix{_, Gc.Lim.most{+l, +k}, _, +st, +ps} Tuple{le, Tuple{room, _}}:
      +t1 = Fs.Prog.blocks(Fs.Prog{st, ps})
      (K.le.trans(Rd.Call.words(c), Load(c), l, K.le.add(Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n)), K.le.trans(Load(c), Nat.add(36n, w), l, few, le)),
        K.le.trans(Ss.Call.room(t1, c), Room(t1), k, call.room(c, t1), room))

# From one call to the next
# -------------------------

# n steps, of which p are left
def goes.up(+x: Ss.Fix, +e: Fl.Step, +n: Nat, +p: Nat, +u: Nat, +u2: Nat, +r: Nt.Res, +less: Gc.Lt(u2, u), +le: Gc.Le(n, Nat.add(3n, p)), h: Goes(x, e, p, u2, r)) -> Goes(x, e, n, u, r):
  match h:
    case Inl{Tuple{more, few}}:
      +t1: L.Hy = L.F{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}
      Inl{(more, K.le.lt(n, Bound(x, u, e), L.le([n, p, u, u2, Last(x, e)], [L.F{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}}, t1, t1, t1], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, (le, (K.lt.le(p, Bound(x, u2, e), few), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), (K.lt.le(u2, u, less), {==}))))))))}
    case Inr{_}:
      h

# a call that is made: r is the run of the function
def goes.made(+x: Ss.Fix, +w: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, +j: Nat, +p: Nat, +r: Nt.Res, less: Gc.Lt(Need(d, j), Need(c, m)), over: K.Yes(Rs.Over.is(Ss.run.bs(j, x, d))), ww: Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w), few: Gc.Le(Load(d), Nat.add(36n, w)), mk: Ss.Is.call(x, d, p, r), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> K.Yes(Rs.Over.is(Ss.run.bs(j, x, d))) -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(36n, w)) -> K.Yes(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> K.Yes(Ss.Go.suits(o2, d)) -> Goes(x, Ss.run.bs(j, x, d), p, Need(d, j), Ss.run.state(p, o2, ws2, h2, x))) -> Goes(x, Ss.run.bs(j, x, d), p, Need(d, j), r):
  match mk:
    case Tuple{+o2, Tuple{+ws2, Tuple{+h2, Tuple{e, Tuple{Tuple{names2, suits2}, Tuple{live2, Tuple{all2, good2}}}}}}}:
      %Equal.sym(Nt.Res, r, Ss.run.state(p, o2, ws2, h2, x), e) : Goes(x, Ss.run.bs(j, x, d), p, Need(d, j), _)
      ih(d, j, p, o2, ws2, h2, less, over, ww, few, good2, live2, all2, names2, suits2)

def next.not(e: Fl.Step, h: K.Yes(Rs.Over.is(e))) -> K.No(Rf.is_next(e)):
  match e:
    case Fl.Step.next{_}:
      K.ff(K.No(Rf.is_next(e)), h)
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

# Flow makes a step
# -----------------

def less.next(+c: Ss.Call, +d: Ss.Call, +m: Nat, +i: Nat, +j: Nat, q: {m == Nat.add(i, 1n+j) : Nat}) -> Gc.Lt(Need(d, j), Need(c, m)):
  +t1: L.E = L.P{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}
  %Equal.sym(Nat, m, Nat.add(i, 1n+j), q) : Gc.Lt(Need(d, j), Need(c, _))
  K.le.lt(Need(d, j), Need(c, Nat.add(i, 1n+j)), L.le([Rd.Call.rank(c), Rd.Call.rank(d), i, j], [L.F{L.V{1n}, L.C{2n}}], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}, L.P{L.V{0n}, L.P{t1, L.P{t1, t1}}}, (rank.two(d), {==})))

def few.next(+w: Nat, +d: Ss.Call, +s: Nat, le: Gc.Le(Rd.Call.words(d), 2n+s), g: Gc.Le(s, w)) -> Gc.Le(Load(d), Nat.add(36n, w)):
  L.le([Rd.Call.words(d), Nat.mul(Rd.Call.rank(d), 17n), s, w], [L.F{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{1n}, L.C{34n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{36n}, L.V{3n}}, (le, (g, (mul.le(Rd.Call.rank(d), 2n, rank.two(d)), {==}))))

def rest.words(+x: Ss.Fix, +w: Nat, +m: Nat, +i: Nat, +j: Nat, +t: Fl.Step, +s: Fl.State, e: {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{s} : Fl.Step}, +q: {m == Nat.add(i, 1n+j) : Nat}, +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), t), w)) -> Rf.Within(w, j, Ss.Fix.bs(x), s):
  {\{Tuple: l => g => (K.le.trans(Fs.State.words(s), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, l, (%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww)), K.le.trans(Fs.Run.words(j, Ss.Fix.bs(x), Ss.step.bs(x, s)), Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), w, g, (%q : Gc.Le(Fs.Run.words(_, Ss.Fix.bs(x), t), w); ww))); \{}} : @h2: Rf.Within(Fs.Run.words(Nat.add(i, 1n+j), Ss.Fix.bs(x), t), j, Ss.Fix.bs(x), s) -> Rf.Within(w, j, Ss.Fix.bs(x), s)}(Rf.within(i, j, Ss.Fix.bs(x), t, s, e))

# Flow is where it was
# --------------------

def less.pass(+c: Ss.Call, +d: Ss.Call, +m: Nat, lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c))) -> Gc.Lt(Need(d, m), Need(c, m)):
  K.le.lt(Need(d, m), Need(c, m), L.le([Rd.Call.rank(c), Rd.Call.rank(d), m], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}}, L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.V{2n}, L.V{2n}}}}, (K.lt.le(Rd.Call.rank(d), Rd.Call.rank(c), lt), {==})))

# Flow cannot end in two ways
def same.end(+x: Ss.Fix, +m: Nat, +i: Nat, +t: Fl.Step, +u: Fl.Step, +e: {Fl.State.run(i, Ss.Fix.bs(x), t) == u : Fl.Step}, no: K.No(Rf.is_next(u)), over: K.Yes(Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), t)))) -> {Fl.State.run(m, Ss.Fix.bs(x), t) == u : Fl.Step}:
  -t1 = Fl.State.run(i, Ss.Fix.bs(x), t)
  %e : {Fl.State.run(m, Ss.Fix.bs(x), t) == _ : Fl.Step}
  %Rf.run.stays(m, i, Ss.Fix.bs(x), t, next.not(Fl.State.run(m, Ss.Fix.bs(x), t), over)) : {_ == t1 : Fl.Step}
  (%K.add.comm(i, m) : {Fl.State.run(_, Ss.Fix.bs(x), t) == t1 : Fl.Step}; Rf.run.stays(i, m, Ss.Fix.bs(x), t, (%Equal.sym(Fl.Step, t1, u, e) : K.No(Rf.is_next(_)); no)))

def full.of(x: Ss.Fix, +w: Nat, lim: Lim.room(x, w), +s: Fl.State, +le: Gc.Le(Fs.State.words(s), w), h: Ss.Is.large(s)) -> K.Yes(Hp.Lim.is_none(Ss.Fix.q(x))):
  match x lim:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      {==}
    case Ss.Fix{_, Gc.Lim.most{_, _}, _, _, _} Tuple{_, Tuple{_, fits}}:
      Empty.absurd(K.Yes(Hp.Lim.is_none(Ss.Fix.q(x))), {\{Tuple: +k => \{Tuple: no => g => K.ft(Empty, (%Slimits.fits.le(k, w, K.le.trans(k, Fs.State.words(s), w, g, le), fits) : K.No(_); no)); \{}}; \{}} : @h2: Ss.Is.large(s) -> Empty}(h))

# LAW: a round
def goes.round(+x: Ss.Fix, +w: Nat, +lim: Lim.room(x, w), +c: Ss.Call, +m: Nat, +n: Nat, +r: Nt.Res, h: Rd.Round(x, Ss.add.max2(x), 3n, n, c, r), +over: K.Yes(Rs.Over.is(Ss.run.bs(m, x, c))), +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Load(c), Nat.add(36n, w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Need(d, j), Need(c, m)) -> K.Yes(Rs.Over.is(Ss.run.bs(j, x, d))) -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Load(d), Nat.add(36n, w)) -> K.Yes(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> K.Yes(Ss.Go.suits(o2, d)) -> Goes(x, Ss.run.bs(j, x, d), p, Need(d, j), Ss.run.state(p, o2, ws2, h2, x))) -> Goes(x, Ss.run.bs(m, x, c), n, Need(c, m), r):
  match h:
    case Inl{Tuple{+i, e}}:
      K.ff(Goes(x, Ss.run.bs(m, x, c), n, Need(c, m), r), (%same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e, {==}, over) : K.Yes(Rs.Over.is(_)); over))
    case Inr{Inl{Tuple{Tuple{+i, e}, g}}}:
      Inr{Inr{(%Equal.sym(Fl.Step, Ss.run.bs(m, x, c), Fl.Step.stuck{}, same.end(x, m, i, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.stuck{}, e, {==}, over)) : Rs.Final(x, _, r); g)}}
    case Inr{Inr{Inl{Tuple{more, lt}}}}:
      +t1 = L.le([Need(c, m), Ss.add.max2(x)], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, {==})
      Inl{(more, K.lt.le.lt(n, Ss.add.max2(x), Bound(x, Need(c, m), Ss.run.bs(m, x, c)), lt, {\{Fl.Step.done: v => L.le([Need(c, m), Ss.add.max2(x), Ds.Done.steps(Ss.Fix.max(x), v)], Nil{}, L.V{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, {==}); \{Fl.Step.next: _ => t1; \{Fl.Step.stuck: t1; \{Fl.Step.wrong: t1; \{}}}}} : @e4: Fl.Step -> Gc.Le(Ss.add.max2(x), Bound(x, Need(c, m), e4))}(Ss.run.bs(m, x, c))))}
    case Inr{Inr{Inr{Inl{g}}}}:
      +t2 = Ss.Call.step(Ss.Fix.bs(x), c)
      Inr{Inl{{\{Tuple: g3 => \{Inl: none => (g3, none); \{Inr: \{Tuple: +i3 => \{Tuple: +u => \{Tuple: +e5 => lg => (g3, {\{Tuple: +j3 => \{Tuple: q2 => _ => {\{Tuple: a2 => _ => full.of(x, w, lim, u, a2, lg); \{}} : @in22: Rf.Within(w, j3, Ss.Fix.bs(x), u) -> K.Yes(Hp.Lim.is_none(Ss.Fix.q(x)))}(rest.words(x, w, m, i3, j3, t2, u, e5, q2, ww)); \{}}; \{}} : @h22: Rf.Left(m, i3, Ss.Fix.bs(x), t2, Ss.step.bs(x, u)) -> K.Yes(Hp.Lim.is_none(Ss.Fix.q(x)))}(Rf.left(m, i3, Ss.Fix.bs(x), t2, u, Ss.step.bs(x, u), e5, {==}, next.not(Ss.run.bs(m, x, c), over)))); \{}}; \{}}; \{}}; \{}}}; \{}} : @h4: Ss.Ends.memory(x, t2, r) -> Ds.Ends.full(x, r)}(g)}}
    case Inr{Inr{Inr{Inr{Inl{g}}}}}:
      match g:
        case Tuple{+i2, Tuple{+s, Tuple{+d2, Tuple{+p2, Tuple{+e2, Tuple{+g2, Tuple{le, Tuple{Tuple{_, n3}, mk}}}}}}}}:
          +t4 = Ss.run.bs(m, x, c)
          +t3 = Ss.Call.step(Ss.Fix.bs(x), c)
          {\{Tuple: +j2 => \{Tuple: +q => +eq => {\{Tuple: a => b => (%eq : Goes(x, _, n, Need(c, m), r); goes.up(x, Ss.run.bs(j2, x, d2), n, p2, Need(c, m), Need(d2, j2), r, less.next(c, d2, m, i2, j2, q), n3, goes.made(x, w, c, m, d2, j2, p2, r, less.next(c, d2, m, i2, j2, q), (%Equal.sym(Fl.Step, Ss.run.bs(j2, x, d2), t4, eq) : K.Yes(Rs.Over.is(_)); over), (%g2 : Gc.Le(Fs.Run.words(j2, Ss.Fix.bs(x), _), w); b), few.next(w, d2, Fs.State.words(s), le, a), mk, ih))); \{}} : @in2: Rf.Within(w, j2, Ss.Fix.bs(x), s) -> Goes(x, t4, n, Need(c, m), r)}(rest.words(x, w, m, i2, j2, t3, s, e2, q, ww)); \{}}; \{}} : @h3: Rf.Left(m, i2, Ss.Fix.bs(x), t3, Ss.Call.step(Ss.Fix.bs(x), d2)) -> Goes(x, t4, n, Need(c, m), r)}(Rf.left(m, i2, Ss.Fix.bs(x), t3, s, Ss.Call.step(Ss.Fix.bs(x), d2), e2, g2, next.not(t4, over)))
    case Inr{Inr{Inr{Inr{Inr{g}}}}}:
      match g:
        case Tuple{+d3, Tuple{+p3, Tuple{+e3, Tuple{+lt2, Tuple{le2, Tuple{Tuple{_, n32}, mk2}}}}}}:
          %Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Call.step(Ss.Fix.bs(x), d3), e3) : Goes(x, Fl.State.run(m, Ss.Fix.bs(x), _), n, Need(c, m), r)
          goes.up(x, Ss.run.bs(m, x, d3), n, p3, Need(c, m), Need(d3, m), r, less.pass(c, d3, m, lt2), n32,
            goes.made(x, w, c, m, d3, m, p3, r, less.pass(c, d3, m, lt2), (%e3 : K.Yes(Rs.Over.is(Fl.State.run(m, Ss.Fix.bs(x), _))); over), (%e3 : Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), _), w); ww), L.le([Rd.Call.words(d3), Nat.mul(Rd.Call.rank(d3), 17n), Rd.Call.words(c), Nat.mul(Rd.Call.rank(c), 17n), w], [L.F{L.V{0n}, L.P{L.C{17n}, L.V{2n}}}, L.F{L.P{L.C{17n}, L.V{1n}}, L.V{3n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.P{L.C{36n}, L.V{4n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{36n}, L.V{4n}}, (le2, (mul.le(1n+Rd.Call.rank(d3), Rd.Call.rank(c), K.lt.le(Rd.Call.rank(d3), Rd.Call.rank(c), lt2)), (few, {==})))), mk2, ih))
