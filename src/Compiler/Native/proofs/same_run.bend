# A call does the same whatever is in the holes and below it, state by state
# =========================================================================
#
# one.bend says that such a run still goes on, or how it ends. Here is also WHERE it is: the same code, the same frames of its own, and an environment that
# differs only at holes, which the code does not use (Ac.Sees). Runs: after n steps or at its end, whichever comes first.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./terms.bend as Te
import ./acts.bend as Ac
import ./exits.bend as Ex
import ./one.bend as O

type Spot is Data:
  # it goes on with the code c and values like e but for the holes hs. js: its own frames
  Spot.on{c: Fl.Code, e: Fl.Val, hs: Nc.Holes(), js: List<&2, Fl.Frame>}
  Spot.back{y: Fl.Val}
  Spot.stuck{}
  Spot.wrong{}

def Spot.holds(o: Spot, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, +s: Fl.Step) -> Data:
  match o:
    case Spot.on{+c, +e, +hs, +js}:
      A.Ex(Fl.Val, u => K.P2(A.Same(hs, e, u), {s == Fl.Step.next{Fl.State{c, u, Ex.Below(js, f, fs)}} : Fl.Step}))
    case Spot.back{+y}:
      {s == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}
    case Spot.stuck{}:
      {s == Fl.Step.stuck{} : Fl.Step}
    case Spot.wrong{}:
      {s == Fl.Step.wrong{} : Fl.Step}

# the code uses no hole
def Spot.sees(o: Spot) -> Data:
  match o:
    case Spot.on{c, _, hs, _}:
      Ac.Sees(c, hs)
    case _:
      Unit

# the spot after m steps says all of the first n steps
def Spot.is_after(o: Spot, +m: Nat, +n: Nat) -> Bool:
  match o:
    case Spot.on{_, _, _, _}:
      Nat.is_eq(m, n)
    case _:
      Nat.is_le(m, n)

# The run
# -------

def Runs(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> Type:
  Sigma<Nat, m => Sigma<Spot, h => (K.P2(A.T(Spot.is_after(h, m, n)), Spot.sees(h)) &
    (@+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() ->
      Spot.holds(h, bs, f, fs, Fl.State.run(m, bs, Fl.Step.next{Fl.State{c, e, Ex.Below(js, f, fs)}}))))>>

# the step from c with e comes to c2 with an environment like e2
def Comes(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs()) -> Data:
  A.Ex(Fl.Val, u => K.P2(A.Same(hs2, e2, u), {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, f, fs)}} : Fl.Step}))

def after.more(h: Spot, -m: Nat, -n: Nat, g: A.T(Spot.is_after(h, m, n))) -> A.T(Spot.is_after(h, 1n+m, 1n+n)):
  match h:
    case Spot.on{_, _, _, _}:
      g
    case Spot.back{_}:
      g
    case Spot.stuck{}:
      g
    case Spot.wrong{}:
      g

def next.holds(+bs: List<&2, Fl.Block>, +m: Nat, +h: Spot, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(),
  w: Comes(bs, c, e, js, c2, e2, hs2, js2, f, fs),
  g: @+u: Fl.Val -> A.Same(hs2, e2, u) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> Spot.holds(h, bs, f, fs, Fl.State.run(m, bs, Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, f, fs)}}))) ->
  Spot.holds(h, bs, f, fs, Fl.State.run(1n+m, bs, Fl.Step.next{Fl.State{c, e, Ex.Below(js, f, fs)}})):
  (+u, (s, q)) = w
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}), Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, f, fs)}}, q) : Spot.holds(h, bs, f, fs, Fl.State.run(m, bs, _))
  g(u, s, f, fs)

def next.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Ac.Fs(),
  r: Runs(bs, n, c2, e2, hs2, js2), w: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> Comes(bs, c, e, js, c2, e2, hs2, js2, f, fs)) -> Runs(bs, 1n+n, c, e0, hs, js):
  (+m, (+h, ((a, z), g))) = r
  (1n+m, (h, ((after.more(h, m, n, a), z), +e => s => +f => +fs => next.holds(bs, m, h, c, e, js, c2, e2, hs2, js2, f, fs, w(e, s, f, fs), g))))

# the call ends with the step of c
def back.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +y: Fl.Val,
  g: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}) -> Runs(bs, 1n+n, c, e0, hs, js):
  (1n, (Spot.back{y}, ((K.le.of_zero(n), Unit{}), g)))

def stuck.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(),
  g: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Fl.Step.stuck{} : Fl.Step}) -> Runs(bs, 1n+n, c, e0, hs, js):
  (1n, (Spot.stuck{}, ((K.le.of_zero(n), Unit{}), g)))

def wrong.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(),
  g: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Fl.Step.wrong{} : Fl.Step}) -> Runs(bs, 1n+n, c, e0, hs, js):
  (1n, (Spot.wrong{}, ((K.le.of_zero(n), Unit{}), g)))

def Later(+bs: List<&2, Fl.Block>, +n: Nat) -> Type:
  @+c: Fl.Code -> @+e0: Fl.Val -> @+hs: Nc.Holes() -> @+js: Ac.Fs() -> Ac.Sees(c, hs) -> Runs(bs, n, c, e0, hs, js)

def push.step(-bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e0: Fl.Val, +ws: Fl.Val, +e: Fl.Val, +hs: Nc.Holes(), +fs: Ac.Fs(), v: {Fl.Atom.vals(e0, as) == Some{ws} : A.MV()}, s: A.Same(hs, e0, e),
  t: A.T(Nc.Atoms.are_there(as, hs))) -> {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, fs}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, ws}, fs}}} : Fl.Step}:
  %Te.atoms.same(hs, e0, e, as, s, t) : {Fl.Step.with(_, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, ws}, fs}}} : Fl.Step}
  %Equal.sym(A.MV(), Fl.Atom.vals(e0, as), Some{ws}, v) : {Fl.Step.with(_, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, ws}, fs}}} : Fl.Step}
  {==}

def push.wrong(-bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e0: Fl.Val, +e: Fl.Val, +hs: Nc.Holes(), +fs: Ac.Fs(), v: {Fl.Atom.vals(e0, as) == None{} : A.MV()}, s: A.Same(hs, e0, e),
  t: A.T(Nc.Atoms.are_there(as, hs))) -> {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, fs}) == Fl.Step.wrong{} : Fl.Step}:
  %Te.atoms.same(hs, e0, e, as, s, t) : {Fl.Step.with(_, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.wrong{} : Fl.Step}
  %Equal.sym(A.MV(), Fl.Atom.vals(e0, as), None{}, v) : {Fl.Step.with(_, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.wrong{} : Fl.Step}
  {==}

def push.comes(+bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e0: Fl.Val, +ws: Fl.Val, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(), v: {Fl.Atom.vals(e0, as) == Some{ws} : A.MV()},
  +s: A.Same(hs, e0, e), t: A.T(Nc.Atoms.are_there(as, hs))) -> Comes(bs, Fl.Code.push{g, as, d}, e, js, d, e0, hs, Con{Fl.Frame{g, ws}, js}, f, fs):
  (e, (s, push.step(bs, g, as, d, e0, ws, e, hs, Ex.Below(js, f, fs), v, s, t)))

def push.one(m: A.MV(), +bs: List<&2, Fl.Block>, +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +v: {Fl.Atom.vals(e0, as) == m : A.MV()},
  +t: A.T(Nc.Atoms.are_there(as, hs)), q: Ac.Sees(d, hs), ih: Later(bs, n)) -> Runs(bs, 1n+n, Fl.Code.push{g, as, d}, e0, hs, js):
  match m:
    case Some{+ws}:
      next.one(bs, n, Fl.Code.push{g, as, d}, e0, hs, js, d, e0, hs, Con{Fl.Frame{g, ws}, js}, ih(d, e0, hs, Con{Fl.Frame{g, ws}, js}, q),
        +e => s => +f => +fs => push.comes(bs, g, as, d, e0, ws, e, hs, js, f, fs, v, s, t))
    case None{}:
      wrong.one(bs, n, Fl.Code.push{g, as, d}, e0, hs, js, +e => s => +f => +fs => push.wrong(bs, g, as, d, e0, e, hs, Ex.Below(js, f, fs), v, s, t))

def ActEq(+o: Ac.Act, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val) -> Type:
  @+e: Fl.Val -> A.Same(hs, e0, e) -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Ac.Act.step(o, e, fs) : Fl.Step}

def OutEq(+o: Ex.Out, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs()) -> Type:
  @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == Ex.Out.step(bs, o, f, fs) : Fl.Step}

def stay.comes(+bs: List<&2, Fl.Block>, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), g: ActEq(Ac.Act.stay{c2}, bs, c, hs, e0), +e: Fl.Val, +s: A.Same(hs, e0, e), +f: Fl.Frame, +fs: Ac.Fs()) ->
  Comes(bs, c, e, js, c2, e0, hs, js, f, fs):
  (e, (s, g(e, s, Ex.Below(js, f, fs))))

def bind.comes(+bs: List<&2, Fl.Block>, +c: Fl.Code, +c2: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs(), g: ActEq(Ac.Act.bind{c2, vs}, bs, c, hs, e0), +e: Fl.Val, +s: A.Same(hs, e0, e), +f: Fl.Frame, +fs: Ac.Fs()) ->
  Comes(bs, c, e, js, c2, Fl.Val.append(e0, vs), hs, js, f, fs):
  (Fl.Val.append(e, vs), (A.same.append(hs, e0, e, vs, s), g(e, s, Ex.Below(js, f, fs))))

def act.one(o: Ac.Act, +bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), r: Ac.Act.ok(o, c0 => k0 => Ac.Good(Ac.Want.free{hs}, c0, k0)) & ActEq(o, bs, c, hs, e0), ih: Later(bs, n)) ->
  Runs(bs, 1n+n, c, e0, hs, js):
  match o:
    case Ac.Act.stay{+c2}:
      (q, g) = r
      next.one(bs, n, c, e0, hs, js, c2, e0, hs, js, ih(c2, e0, hs, js, q), +e => s => +f => +fs => stay.comes(bs, c, c2, hs, e0, js, g, e, s, f, fs))
    case Ac.Act.bind{+c2, +vs}:
      (q, g) = r
      next.one(bs, n, c, e0, hs, js, c2, Fl.Val.append(e0, vs), hs, js, ih(c2, Fl.Val.append(e0, vs), hs, js, q), +e => s => +f => +fs => bind.comes(bs, c, c2, vs, hs, e0, js, g, e, s, f, fs))
    case Ac.Act.stuck{}:
      (_, g) = r
      stuck.one(bs, n, c, e0, hs, js, +e => s => +f => +fs => g(e, s, Ex.Below(js, f, fs)))
    case Ac.Act.wrong{}:
      (_, g) = r
      wrong.one(bs, n, c, e0, hs, js, +e => s => +f => +fs => g(e, s, Ex.Below(js, f, fs)))

def out.of(o: Ex.Out, +bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), g: OutEq(o, bs, c, hs, e0, js), ih: Later(bs, n)) -> Runs(bs, 1n+n, c, e0, hs, js):
  match o:
    case Ex.Out.on{+c2, +e2, +js2}:
      next.one(bs, n, c, e0, hs, js, c2, e2, Nil{}, js2, ih(c2, e2, Nil{}, js2, O.sees.nil(c2)), +e => s => +f => +fs => (e2, (A.same.refl(Nil{}, e2), g(e, s, f, fs))))
    case Ex.Out.back{+y}:
      back.one(bs, n, c, e0, hs, js, y, g)
    case Ex.Out.stuck{}:
      stuck.one(bs, n, c, e0, hs, js, g)
    case Ex.Out.wrong{}:
      wrong.one(bs, n, c, e0, hs, js, g)

def inner.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), i: Ac.Instr(bs, c, hs, e0, c0 => k0 => Ac.Good(Ac.Want.free{hs}, c0, k0)), ih: Later(bs, n)) -> Runs(bs, 1n+n, c, e0, hs, js):
  (o, r) = i
  act.one(o, bs, n, c, e0, hs, js, r, ih)

def out.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), i: Ex.Leaves(bs, c, hs, e0, js), ih: Later(bs, n)) -> Runs(bs, 1n+n, c, e0, hs, js):
  (o, r) = i
  out.of(o, bs, n, c, e0, hs, js, r, ih)

def stuck.leaves(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +js: Ac.Fs()) -> Ex.Leaves(bs, Fl.Code.stuck{}, hs, e0, js):
  (Ex.Out.stuck{}, +e => s => +f => +fs => {==})

# the next step of c, and then the rest
def step.one(+bs: List<&2, Fl.Block>, +l: Nat, c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), q: Ac.Sees(c, hs), ih: Later(bs, l)) -> Runs(bs, 1n+l, c, e0, hs, js):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      (t, r) = q
      push.one(Fl.Atom.vals(e0, as), bs, l, g, as, d, e0, hs, js, {==}, t, r, ih)
    case Fl.Code.op{+o, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.op{o, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.op{o, d}, t, r), ih)
    case Fl.Code.open{+a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.open{a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.open{a, d}, t, r), ih)
    case Fl.Code.split{+z, +a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.split{z, a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.split{z, a, d}, t, r), ih)
    case Fl.Code.unpair{+a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.unpair{a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.unpair{a, d}, t, r), ih)
    case Fl.Code.pair{+z, +a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.pair{z, a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.pair{z, a, d}, t, r), ih)
    case Fl.Code.data{+a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.data{a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.data{a, d}, t, r), ih)
    case Fl.Code.rfl{+a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.rfl{a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.rfl{a, d}, t, r), ih)
    case Fl.Code.mat{+a, +k, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.mat{a, k, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.mat{a, k, h, m}, t, r), ih)
    case Fl.Code.norm{+a, +d}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.norm{a, d}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.norm{a, d}, t, r), ih)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.arm{a, k, n, h, o, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.arm{a, k, n, h, o, m}, t, r), ih)
    case Fl.Code.more{+a, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.more{a, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.more{a, h, m}, t, r), ih)
    case Fl.Code.num{+z, +a, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.num{z, a, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.num{z, a, h, m}, t, r), ih)
    case Fl.Code.len{+a, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.len{a, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.len{a, h, m}, t, r), ih)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.test{z, a, b, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.test{z, a, b, h, m}, t, r), ih)
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.at{a, n, i, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.at{a, n, i, h, m}, t, r), ih)
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}:
      (t, r) = q
      inner.one(bs, l, Fl.Code.put{a, n, i, x, h, m}, e0, hs, js, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.put{a, n, i, x, h, m}, t, r), ih)
    case Fl.Code.ret{+a}:
      out.one(bs, l, Fl.Code.ret{a}, e0, hs, js, Ex.ret.leaves(bs, hs, e0, js, a, q), ih)
    case Fl.Code.eval{+a}:
      out.one(bs, l, Fl.Code.eval{a}, e0, hs, js, Ex.eval.leaves(bs, hs, e0, js, a, q), ih)
    case Fl.Code.app{+z, +a, +b}:
      out.one(bs, l, Fl.Code.app{z, a, b}, e0, hs, js, Ex.app.leaves(bs, hs, e0, js, z, a, b, q), ih)
    case Fl.Code.apply{+z, +a, +b}:
      out.one(bs, l, Fl.Code.apply{z, a, b}, e0, hs, js, Ex.apply.leaves(bs, hs, e0, js, z, a, b, q), ih)
    case Fl.Code.jump{+f, +as}:
      out.one(bs, l, Fl.Code.jump{f, as}, e0, hs, js, Ex.jump.leaves(bs, hs, e0, js, f, as, q), ih)
    case Fl.Code.min{+a, +b}:
      out.one(bs, l, Fl.Code.min{a, b}, e0, hs, js, Ex.min.leaves(bs, hs, e0, js, a, b, q), ih)
    case Fl.Code.stuck{}:
      out.one(bs, l, Fl.Code.stuck{}, e0, hs, js, stuck.leaves(bs, hs, e0, js), ih)

# LEMMA: a run whose code uses no hole is one run
def runs(+bs: List<&2, Fl.Block>, n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), q: Ac.Sees(c, hs)) -> Runs(bs, n, c, e0, hs, js):
  match n:
    case 0n:
      (0n, (Spot.on{c, e0, hs, js}, (({==}, q), +e => s => +f => +fs => (e, (s, {==})))))
    case 1n+(+p):
      step.one(bs, p, c, e0, hs, js, q, +c2 => +e2 => +hs2 => +js2 => q2 => runs(bs, p, c2, e2, hs2, js2, q2))
