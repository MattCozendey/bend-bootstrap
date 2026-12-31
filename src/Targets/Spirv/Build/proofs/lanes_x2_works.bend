# X2: a dispatch while all lanes are at work
# ==========================================
#
# dispatch: X.Dispatch.law of lanes_x2.bend in the place works, from the laws of lanes_x2_laws.bend: what the host starts (Module.law), the dispatch (Works.law), and what comes after the
# last call of a turn (Done.law). Then the place is boots.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# Flow
# ----

def done.stays(m: Nat, +bs: S.Blocks(), +v: Fl.Val) -> {Fl.State.run(m, bs, Fl.Step.done{v}) == Fl.Step.done{v} : Fl.Step}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Val.of(s: Fl.Step, v: Fl.Val) -> Fl.Val:
  match s:
    case Fl.Step.done{w}:
      w
    case _:
      v

def done.more(+n: Nat, +m: Nat, +bs: S.Blocks(), +s: Fl.Step, +v: Fl.Val, +e: {Fl.State.run(n, bs, s) == Fl.Step.done{v} : Fl.Step}) -> {Fl.State.run(Nat.add(n, m), bs, s) == Fl.Step.done{v} : Fl.Step}:
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), Rs.run.add(n, m, bs, s)) : {_ == Fl.Step.done{v} : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.done{v}, e) : {Fl.State.run(m, bs, _) == Fl.Step.done{v} : Fl.Step}
  done.stays(m, bs, v)

# a run ends with one value
def done.one(+n: Nat, +m: Nat, +bs: S.Blocks(), +s: Fl.Step, +v: Fl.Val, +w: Fl.Val, +e: {Fl.State.run(n, bs, s) == Fl.Step.done{v} : Fl.Step}, +g: {Fl.State.run(m, bs, s) == Fl.Step.done{w} : Fl.Step}) -> {v == w : Fl.Val}:
  Equal.cong(Fl.Step, Fl.Val, x => Val.of(x, v), Fl.Step.done{v}, Fl.Step.done{w}, Equal.trans(Fl.Step, Fl.Step.done{v}, Fl.State.run(Nat.add(n, m), bs, s), Fl.Step.done{w}, Equal.sym(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.Step.done{v}, done.more(n, m, bs, s, v, e)),
    (%K.add.comm(m, n) : {Fl.State.run(_, bs, s) == Fl.Step.done{w} : Fl.Step}; done.more(m, n, bs, s, w, g))))

# How many dispatches are left
# ----------------------------

def fewer.sum(+c2: Nat, +c: Nat, +d: Nat, +n: Nat, +h: Lo.Le(1n+c2, c), +g: Lo.Le(Nat.add(c, d), n)) -> Lo.Le(1n+Nat.add(c2, d), n):
  K.le.trans(1n+Nat.add(c2, d), Nat.add(c, d), n, (%K.add.comm(d, 1n+c2) : Lo.Le(_, Nat.add(c, d)); %K.add.comm(d, c) : Lo.Le(Nat.add(d, 1n+c2), _); K.le.mono(d, 1n+c2, c, h)), g)

def fewer.tail(+c2: Nat, +c: Nat, +d: Nat, +n: Nat, +h: Lo.Le(1n+c2, c), +g: Lo.Le(Nat.add(c, d), n)) -> Lo.Le(1n+d, n):
  K.le.trans(1n+d, 1n+Nat.add(c2, d), n, K.le.right(c2, d), fewer.sum(c2, c, d, n, h, g))

def Counted(left: Maybe<&2, Nat>, +p: X.Place, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Data:
  Hp.Ex(Maybe<&2, Nat>, l => Gc.And(X.Fewer(left, l), X.Counts(l, p, z, s, xs)))

def on.rank(+n: Nat, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +b: Nat, +v: Fl.Val, +c: Nat, +m: Nat, +e: {Fl.State.run(b, X.Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step}, +le: Lo.Le(Nat.add(c, Nat.add(X.Done.steps(X.Fixed.size(z), s, v, xs), m)), n),
  +g: X.Rest.after(xs, z, Fs.Val.turn(v), m), c2: Maybe<&2, Nat>, f: X.Fewer(Some{c}, c2)) -> Counted(Some{n}, X.Place.works{c2}, z, s, xs):
  match c2:
    case Some{+c3}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, xs), m) : Nat}
      Tuple{Some{Nat.add(c3, d)}, Tuple{fewer.sum(c3, c, d, n, f, le), Tuple{b, Tuple{v, Tuple{c3, Tuple{m, Tuple{e, Tuple{{==}, Tuple{K.le.refl(Nat.add(c3, d)), g}}}}}}}}}
    case None{}:
      Empty.absurd(Counted(Some{n}, X.Place.works{None{}}, z, s, xs), f)

def over.rank(+n: Nat, +z: X.Fixed, +s: Fl.Step, +s2: Fl.Step, +xs: X.Bs(), +v: Fl.Val, +c: Nat, +m: Nat, +le: Lo.Le(Nat.add(c, Nat.add(X.Done.steps(X.Fixed.size(z), s, v, xs), m)), n),
  +g: X.Rest.after(xs, z, Fs.Val.turn(v), m), c2: Maybe<&2, Nat>, f: X.Fewer(Some{c}, c2)) -> Counted(Some{n}, X.Place.boots{Br.Says.gives{Fs.Val.turn(v)}, X.Done.steps(X.Fixed.size(z), s, v, xs)}, z, s2, xs):
  match c2:
    case Some{+c3}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, xs), m) : Nat}
      Tuple{Some{d}, Tuple{fewer.tail(c3, c, d, n, f, le), Tuple{m, Tuple{K.le.refl(d), g}}}}
    case None{}:
      Empty.absurd(Counted(Some{n}, X.Place.boots{Br.Says.gives{Fs.Val.turn(v)}, X.Done.steps(X.Fixed.size(z), s, v, xs)}, z, s2, xs), f)

# the turn goes on
def counts.on(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +c0: Maybe<&2, Nat>, +c2: Maybe<&2, Nat>, h: X.Counts(left, X.Place.works{c0}, z, s, xs), f: X.Fewer(c0, c2)) -> Counted(left, X.Place.works{c2}, z, s, xs):
  match left h:
    case None{} _:
      Tuple{None{}, Tuple{Unit{}, Unit{}}}
    case Some{+n} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+rk, Tuple{+le, +g}}}}}}}:
      on.rank(n, z, s, xs, b, v, c, m, e, le, g, c2, (%rk : X.Fewer(_, c2); f))

# the turn is over, with the value w
def counts.over(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +s2: Fl.Step, +xs: X.Bs(), +c0: Maybe<&2, Nat>, +c2: Maybe<&2, Nat>, +w: Fl.Val, +a: Nat, +ea: {Fl.State.run(a, X.Fixed.blocks(z), s) == Fl.Step.done{w} : Fl.Step},
  h: X.Counts(left, X.Place.works{c0}, z, s, xs), f: X.Fewer(c0, c2)) -> Counted(left, X.Place.boots{Br.Says.gives{Fs.Val.turn(w)}, X.Done.steps(X.Fixed.size(z), s, w, xs)}, z, s2, xs):
  match left h:
    case None{} _:
      Tuple{None{}, Tuple{Unit{}, Unit{}}}
    case Some{+n} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+rk, Tuple{+le, +g}}}}}}}:
      %done.one(b, a, X.Fixed.blocks(z), s, v, w, e, ea) : Counted(Some{n}, X.Place.boots{Br.Says.gives{Fs.Val.turn(_)}, X.Done.steps(X.Fixed.size(z), s, _, xs)}, z, s2, xs)
      over.rank(n, z, s, s2, xs, v, c, m, le, g, c2, (%rk : X.Fewer(_, c2); f))

# The host's side of a dispatch
# -----------------------------

def Flat(+u: Mm.Buffers) -> Data:
  {Mm.Buffers.settle(u) == u : Mm.Buffers}

# the lanes ls on m end with u, and x is their start: then the host serves x, and u has no marks
def served(+z: X.Fixed, +k: Nat, +c: Ln.Code, +u: Mm.Buffers, +r: Ds.Run, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +ex: {x == Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}} : Sv.Spirv.Next}, +le: Lo.Le(k, X.Fixed.b(z)),
  d: Od.Done(k, c, u, r, order)) -> Flat(u) & On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, ts, gs, xs, qs):
  match d:
    case Tuple{+m, Tuple{+ds, Tuple{Tuple{+l, +en}, g}}}:
      Tuple{(%en : Flat(_); Se.twice(ds)), (%Equal.sym(Sv.Spirv.Next, x, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, ex) : On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, _, order, ts, gs, xs, qs);
        On.served(X.Fixed.b(z), X.Fixed.host(z), c, u, r, order, ts, gs, xs, qs, Tuple{m, Tuple{ds, Tuple{Tuple{K.le.trans(m, k, X.Fixed.b(z), l, le), en}, g}}}))}

# The state after it
# ------------------

def bank.back(odd: Bool) -> {N.Other(X.Bank(Bool.not(odd))) == X.Bank(odd) : U32}:
  match odd:
    case True{}:
      {==}
    case False{}:
      {==}

def turn.last(+z: X.Fixed, +s: Fl.Step, odd: Bool, +e: U32, +w0: Nat, +w: Nat) -> {M.Turn.last(X.Turn.of(z, s, X.Bank(Bool.not(odd)), e, w), w0) == X.Turn.of(z, s, X.Bank(odd), e, w0) : N.Turn}:
  match odd:
    case True{}:
      {==}
    case False{}:
      {==}

# what is true of the session and of the numbers, for each of the two ends
def Same(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs()) -> Data:
  Gc.And(X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), X.Fixed.fine(z))

def Next(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers) -> Type:
  Sigma<X.Pos, v => X.Held(False{}, z, v, u) & Gc.And(X.Fewer(left, X.Pos.left(v)), Gc.And({X.Pos.xs(v) == xs : X.Bs()}, {X.Pos.qs(v) == qs : X.Bs()}))>

# the turn goes on. All is said of u, which has no marks
def next.on(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers, +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +few: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +flat: Flat(u), +sz: X.Sized(X.Fixed.two(z), X.Fixed.most(z), u), +ct: S.Control.is(u, 1, 1), +c: Maybe<&2, Nat>, cn: Counted(left, X.Place.works{c}, z, s, xs),
  st: X.Work(z, X.Turn.of(z, s, X.Bank(odd), e, w0), u, c), +ask: X.Asked(X.Fixed.two(z), X.Run.free(X.Fixed.run(z)), u), +rm: X.Room(X.Run.free(X.Fixed.run(z)), X.Turn.of(z, s, X.Bank(odd), e, w0), u)) -> Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u):
  match same cn:
    case Tuple{+wh, +fi} Tuple{+l, Tuple{+fw, +co}}:
      +t0 = {X.Turn.of(z, s, X.Bank(odd), e, w0) : N.Turn}
      +fr = {X.Run.free(X.Fixed.run(z)) : Bool}
      +b = {Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, flat) : {u == Mm.Buffers.settle(u) : Mm.Buffers}}
      Tuple{X.Pos{X.Place.works{c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, l}, Tuple{Tuple{Tuple{st, Tuple{(%b : X.Sized(X.Fixed.two(z), X.Fixed.most(z), _); sz), Tuple{(%b : X.Asked(X.Fixed.two(z), fr, _); ask), (%b : X.Room(fr, t0, _); rm)}}},
        Tuple{wh, Tuple{fi, Tuple{Tuple{few, (%b : S.Control.is(_, 1, 1); ct)}, co}}}}, Tuple{fw, Tuple{{==}, {==}}}}}

# the turn is over, with the value v
def next.over(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +u: Mm.Buffers, +v: Fl.Val, +a: Nat, +ea: {Fl.State.run(a, X.Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step}, +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +few: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +flat: Flat(u), +sz: X.Sized(X.Fixed.two(z), X.Fixed.most(z), u), +ct: S.Control.is(u, 1, 1),
  cn: Counted(left, X.Place.boots{Br.Says.gives{Fs.Val.turn(v)}, X.Done.steps(X.Fixed.size(z), s, v, xs)}, z, Br.Start.next(Fs.Val.turn(v), xs, s), xs),
  bo: Br.Boots(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), Br.Says.gives{Fs.Val.turn(v)}, X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), X.Bank(odd), e, w0), xs, u)) -> Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u):
  match same cn:
    case Tuple{Tuple{+at, Tuple{+es, Tuple{+ex, +eq}}}, +fi} Tuple{+l, Tuple{+fw, +co}}:
      +y = {Fs.Val.turn(v) : Fs.Turn}
      +s2 = {Br.Start.next(y, xs, s) : Fl.Step}
      +p = {X.Place.boots{Br.Says.gives{y}, X.Done.steps(X.Fixed.size(z), s, v, xs)} : X.Place}
      +b = {Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, flat) : {u == Mm.Buffers.settle(u) : Mm.Buffers}}
      +en = {Tuple{a, (%es : {Fs.Step.turn(Fl.State.run(a, X.Fixed.blocks(z), _)) == y : Fs.Turn}; Equal.cong(Fl.Step, Fs.Turn, x => Fs.Step.turn(x), Fl.State.run(a, X.Fixed.blocks(z), s), Fl.Step.done{v}, ea))} : Hp.Ex(Nat, m => {F.Turn(m, X.Fixed.blocks(z), k, j) == y : Fs.Turn})}
      +e2 = {(%ex : {s2 == Br.Start.next(y, _, X.Start(k, j)) : Fl.Step}; %es : {s2 == Br.Start.next(y, xs, _) : Fl.Step}; {==}) : {s2 == Br.Start.next(y, us, X.Start(k, j)) : Fl.Step}}
      Tuple{X.Pos{p, t, n, us, asked, k, j, s2, xs, qs, odd, e, w0, l}, Tuple{Tuple{Tuple{bo, (%b : X.Sized(X.Fixed.two(z), X.Fixed.most(z), _); sz)},
        Tuple{Tuple{Tuple{at, en}, Tuple{e2, Tuple{ex, eq}}}, Tuple{fi, Tuple{Tuple{few, (%b : S.Control.is(_, 1, 1); ct)}, co}}}}, Tuple{fw, Tuple{{==}, {==}}}}}

# the run that a state at the last call comes from. The state is used up, so it comes back
def Ran(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +v: Fl.Val) -> Type:
  Hp.Ex(Nat, a => {Fl.State.run(a, X.Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step}) & N.Means(X.Turn.of(z, s, r, e, w), N.Alone(Ss.Call.done{v}, None{}))

def ran(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +v: Fl.Val, m: N.Means(X.Turn.of(z, s, r, e, w), N.Alone(Ss.Call.done{v}, None{}))) -> Ran(z, s, r, e, w, v):
  match m:
    case Tuple{Tuple{Tuple{Tuple{Tuple{+a, +g}, more}, rest}, others}, own}:
      Tuple{Tuple{a, g}, Tuple{Tuple{Tuple{Tuple{Tuple{a, g}, more}, rest}, others}, own}}

# The law
# -------

def legal(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), same: Same(z, t, n, us, asked, k, j, s, xs, qs)) -> L.Legal(z, s):
  match same:
    case Tuple{Tuple{+at, Tuple{+es, _}}, +fine}:
      Tuple{fine, Tuple{t, Tuple{n, Tuple{us, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}}

# the turn is over
def ended(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +u: Mm.Buffers, done: L.Done.law(), +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +few: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +flat: Flat(u), +sz: X.Sized(X.Fixed.two(z), X.Fixed.most(z), u), +ct: S.Control.is(u, 1, 1),
  +cn: X.Counts(left, X.Place.works{c0}, z, s, xs), +c2: Maybe<&2, Nat>, +fall: X.Fewer(c0, c2), +v: Fl.Val, r: Ran(z, s, X.Bank(odd), e, w0, v), +wk: N.Works.now(X.Turn.of(z, s, X.Bank(odd), e, w0), N.Alone(Ss.Call.done{v}, None{}), u)) -> Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u):
  match sz r:
    case Tuple{+s1, Tuple{+s2, Tuple{+s3, +pm}}} Tuple{Tuple{+a, +ea}, me}:
      +b = {Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, flat) : {u == Mm.Buffers.settle(u) : Mm.Buffers}}
      +nx = {Br.Start.next(Fs.Val.turn(v), xs, s) : Fl.Step}
      next.over(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u, v, a, ea, same, few, flat, Tuple{s1, Tuple{s2, Tuple{s3, pm}}}, ct, counts.over(left, z, s, nx, xs, c0, c2, v, a, ea, cn, fall),
        done(z)(s)(v)(xs)(X.Bank(odd))(e)(w0)(u)(legal(z, t, n, us, asked, k, j, s, xs, qs, same))(me)((%b : N.Works.now(X.Turn.of(z, s, X.Bank(odd), e, w0), N.Alone(Ss.Call.done{v}, None{}), _); wk))((%b : Br.Pages.most(_, X.Fixed.most(z)); pm)))

def left.of(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +u: Mm.Buffers, done: L.Done.law(), +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +few: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +flat: Flat(u), +cn: X.Counts(left, X.Place.works{c0}, z, s, xs), h: L.Left(z, X.Turn.of(z, s, X.Bank(odd), e, w0), c0, u)) -> Next(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u):
  match h:
    case Tuple{+c2, Tuple{Inl{Tuple{+v, Tuple{me, +wk}}}, Tuple{+fall, Tuple{+sz, +ct}}}}:
      ended(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, u, done, same, few, flat, sz, ct, cn, c2, fall, v, ran(z, s, X.Bank(odd), e, w0, v, me), wk)
    case Tuple{+c2, Tuple{Inr{Tuple{st, Tuple{+ask, +rm}}}, Tuple{+fall, Tuple{+sz, +ct}}}}:
      next.on(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, u, same, few, flat, sz, ct, c2, counts.on(left, z, s, xs, c0, c2, cn, fall), st, ask, rm)

def Goes(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next) -> Type:
  X.Dispatched(z, X.Pos{X.Place.works{c0}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, x)

def joined(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +u: Mm.Buffers, a: On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), +odd2: Bool, +e2: U32, +w: Nat, b: Next(z, t, n, us, asked, k, j, s, xs, qs, odd2, e2, w, left, u)) ->
  Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, x):
  match b:
    case Tuple{+v, Tuple{h, c1}}:
      Tuple{c, Tuple{u, Tuple{v, Tuple{a, Tuple{h, c1}}}}}

def after(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +u: Mm.Buffers, +e2: U32, +w: Nat, done: L.Done.law(), +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +few: Gc.And(L.Epoch.few(e2), X.Lanes.fine(w)), +cn: X.Counts(left, X.Place.works{c0}, z, s, xs), lf: L.Left(z, X.Turn.of(z, s, X.Bank(Bool.not(odd)), e2, w), c0, u),
  a: Flat(u) & On.Served(X.Fixed.b(z), X.Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, x):
  match a:
    case Tuple{+flat, sv}:
      joined(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, x, c, u, sv, Bool.not(odd), e2, w, left.of(z, t, n, us, asked, k, j, s, xs, qs, Bool.not(odd), e2, w, c0, left, u, done, same, few, flat, cn, lf))

# after the dispatch
def worked(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +c: Ln.Code, +m: Nat, +r: Ds.Run, +w: Nat, +ex: {x == Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}, +le: Lo.Le(m, X.Fixed.b(z)),
  done: L.Done.law(), +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +w1: X.Lanes.fine(w), +cn: X.Counts(left, X.Place.works{c0}, z, s, xs), h: Sigma<Mm.Buffers, u => Od.Done(m, c, u, r, order) & Sigma<U32, e2 => L.Epoch.few(e2) & L.Left(z, X.Turn.of(z, s, X.Bank(Bool.not(odd)), e2, w), c0, u)>>) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, x):
  match h:
    case Tuple{+u, Tuple{d, Tuple{+e2, Tuple{+fw, lf}}}}:
      after(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, x, c, u, e2, w, done, same, Tuple{fw, w1}, cn, lf, served(z, m, c, u, r, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs, ex, le, d))

def work.at(work: L.Works.law(), +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> L.Works.goes(z, s, r, e, w, d, w0, c, bs, ls, k, m, order):
  work(z)(s)(r)(e)(w)(d)(w0)(c)(bs)(ls)(k)(m)(order)

def work.use(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>, g: L.Works.goes(z, s, r, e, w, d, w0, c, bs, ls, k, m, order), +l: L.Legal(z, s), +w1: X.Lanes.fine(w0), st: X.Work(z, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), bs, c), +fi: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), +an: M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs)), sts: M.Starts(d, ls, k, m, Mm.Buffers.settle(bs)),
  +kp: Gc.And(L.Kept(z, Mm.Buffers.settle(bs)), Gc.And(X.Room(X.Run.free(X.Fixed.run(z)), M.Turn.last(X.Turn.of(z, s, r, e, w), w0), Mm.Buffers.settle(bs)), L.Epoch.few(e)))) -> L.Works.after(z, s, r, e, w, d, w0, c, bs, ls, k, m, order):
  g(l)(w1)(st)(fi)(an)(sts)(kp)

def min.le(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+c 1n+d:
      min.le(c, d)

# as many lanes as M.Wide gives
def wide.fine(+n: Nat, +h: Gc.Le(1n, M.Wide(n))) -> X.Lanes.fine(M.Wide(n)):
  Tuple{h, min.le(N.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))}

def started(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, work: L.Works.law(), done: L.Done.law(), +same: Same(z, t, n, us, asked, k, j, s, xs, qs), +b1: Mm.Buffers, st: X.Work(z, X.Turn.of(z, s, X.Bank(odd), e, w0), b1, c0), +sz: X.Sized(X.Fixed.two(z), X.Fixed.most(z), Mm.Buffers.settle(b1)),
  +an: M.Answered(X.Fixed.two(z), Mm.Buffers.settle(b1)), +rm: X.Room(X.Run.free(X.Fixed.run(z)), X.Turn.of(z, s, X.Bank(odd), e, w0), Mm.Buffers.settle(b1)), +fw: L.Epoch.few(e), +w1: X.Lanes.fine(w0), +ct: S.Control.is(Mm.Buffers.settle(b1), 1, 1), +cn: X.Counts(left, X.Place.works{c0}, z, s, xs),
  +eb: {On.Fresh(bs, Sv.Spirv.turn(ts)) == b1 : Mm.Buffers}, h: L.Started(z, order, ts, gs, xs, qs, bs)) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs)):
  match h:
    case Tuple{M.Disp{+dn, +dz, +dk}, Tuple{+ls, Tuple{+c, Tuple{+r, Tuple{Tuple{+ex, +le}, Tuple{sts, Tuple{+f1, Tuple{Tuple{+w2, +f2}, +f3}}}}}}}}:
      +d = {M.Disp{dn, dz, dk} : M.Disp}
      +w = {M.Wide(dn) : Nat}
      +odd2 = {Bool.not(odd) : Bool}
      +t1 = {X.Turn.of(z, s, X.Bank(odd2), e, w) : N.Turn}
      +t0 = {X.Turn.of(z, s, X.Bank(odd), e, w0) : N.Turn}
      +el = {Equal.sym(N.Turn, M.Turn.last(t1, w0), t0, turn.last(z, s, odd, e, w0, w)) : {t0 == M.Turn.last(t1, w0) : N.Turn}}
      worked(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), c, Nat.mul(dn, r), Ds.Run.on{ls, Mm.Buffers.settle(b1)}, w,
        (%eb : {Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(_)}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}; ex), le, done, same, wide.fine(dn, w2), cn,
        work.use(z, s, X.Bank(odd2), e, w, d, w0, c0, b1, ls, c, r, order, work.at(work, z, s, X.Bank(odd2), e, w, d, w0, c0, b1, ls, c, r, order), legal(z, t, n, us, asked, k, j, s, xs, qs, same), w1, (%el : X.Work(z, _, b1, c0); st), (%eb : M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(_)); Tuple{f1, Tuple{Tuple{w2, f2}, f3}}), an,
          (%eb : M.Starts(d, ls, c, r, Mm.Buffers.settle(_)); sts), Tuple{Tuple{sz, ct}, Tuple{(%el : X.Room(X.Run.free(X.Fixed.run(z)), _, Mm.Buffers.settle(b1)); rm), fw}}))

# LAW: Dispatch.law in this place
def dispatch(module: L.Module.law(), work: L.Works.law(), done: L.Done.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +c0: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers,
  h: X.Held(True{}, z, X.Pos{X.Place.works{c0}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts)))) -> Goes(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, X.Goes(z, X.Pos{X.Place.works{c0}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs)):
  match h:
    case Tuple{Tuple{st, Tuple{+sz, Tuple{+an, +rm}}}, Tuple{+wh, Tuple{+fine, Tuple{Tuple{Tuple{+fw, +w1}, +ct}, +cn}}}}:
      started(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c0, left, order, ts, gs, bs, work, done, Tuple{wh, fine}, On.Fresh(bs, Sv.Spirv.turn(ts)), st, sz, an, rm, fw, w1, ct, cn, {==}, module(z)(order)(ts)(gs)(xs)(qs)(bs)(fine)(ct)(sz))
