# lanes: two runs of one call go side by side
# ===========================================
#
# ../../Native/proofs/one.bend says where a call ends, whatever is in the holes. Here: with other values in the holes the run is in the same code with the same frames after each number of steps, or it
# is at the same step. So a frame that the call pushes is the same for the helper that has holes and for the owner that has the values.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ./sim_spec.bend as Ss
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/terms.bend as Te
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/exits.bend as Ex
import ../../Native/proofs/one.bend as On

# two states that differ in their environment only, and that end their block with the same call, if at all
def Beside(-s: Fl.Step, -t: Fl.Step) -> Data:
  A.Ex(Fl.Code, c => A.Ex(Fl.Val, e => A.Ex(Fl.Val, u => A.Ex(Ac.Fs(), fs => K.P2({s == Fl.Step.next{Fl.State{c, e, fs}} : Fl.Step}, K.P2({t == Fl.Step.next{Fl.State{c, u, fs}} : Fl.Step}, {Ss.Tail.call(Fl.State{c, e, fs}) == Ss.Tail.call(Fl.State{c, u, fs}) : Maybe<&2, Ss.Call>}))))))

def Par(-s: Fl.Step, -t: Fl.Step) -> Type:
  Either<{s == t : Fl.Step}, Beside(s, t)>

def Twins(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> Type:
  @+e: Fl.Val -> A.Same(hs, e0, e) -> @+u: Fl.Val -> A.Same(hs, e0, u) -> @+f: Fl.Frame -> @+fs: Ac.Fs() ->
    Par(Fl.State.run(n, bs, Fl.Step.next{Fl.State{c, e, Ex.Below(js, f, fs)}}), Fl.State.run(n, bs, Fl.Step.next{Fl.State{c, u, Ex.Below(js, f, fs)}}))

def next.par(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Ac.Fs(), +f: Fl.Frame, +fs: Ac.Fs(), a: On.Comes(bs, c, e, js, c2, e2, hs2, js2, f, fs), b: On.Comes(bs, c, u, js, c2, e2, hs2, js2, f, fs), r: Twins(bs, n, c2, e2, hs2, js2)) ->
  Par(Fl.State.run(1n+n, bs, Fl.Step.next{Fl.State{c, e, Ex.Below(js, f, fs)}}), Fl.State.run(1n+n, bs, Fl.Step.next{Fl.State{c, u, Ex.Below(js, f, fs)}})):
  (+x, (s, p)) = a
  (+y, (t, q)) = b
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}), Fl.Step.next{Fl.State{c2, x, Ex.Below(js2, f, fs)}}, p) : Par(Fl.State.run(n, bs, _), Fl.State.run(n, bs, Fl.State.step(bs, Fl.State{c, u, Ex.Below(js, f, fs)})))
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, u, Ex.Below(js, f, fs)}), Fl.Step.next{Fl.State{c2, y, Ex.Below(js2, f, fs)}}, q) : Par(Fl.State.run(n, bs, Fl.Step.next{Fl.State{c2, x, Ex.Below(js2, f, fs)}}), Fl.State.run(n, bs, _))
  r(x)(s)(y)(t)(f)(fs)

def next.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Ac.Fs(), r: Twins(bs, n, c2, e2, hs2, js2),
  a: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> On.Comes(bs, c, e, js, c2, e2, hs2, js2, f, fs), b: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> On.Comes(bs, c, e, js, c2, e2, hs2, js2, f, fs)) -> Twins(bs, 1n+n, c, e0, hs, js):
  +e => s => +u => t => +f => +fs => next.par(bs, n, c, e, u, js, c2, e2, hs2, js2, f, fs, a(e, s, f, fs), b(u, t, f, fs), r)

# both come to the step z
def end.par(+bs: List<&2, Fl.Block>, +n: Nat, +s: Fl.State, +t: Fl.State, +z: Fl.Step, p: {Fl.State.step(bs, s) == z : Fl.Step}, q: {Fl.State.step(bs, t) == z : Fl.Step}) -> Par(Fl.State.run(1n+n, bs, Fl.Step.next{s}), Fl.State.run(1n+n, bs, Fl.Step.next{t})):
  Inl{Equal.cong(Fl.Step, Fl.Step, x => Fl.State.run(n, bs, x), Fl.State.step(bs, s), Fl.State.step(bs, t), Equal.trans(Fl.Step, Fl.State.step(bs, s), z, Fl.State.step(bs, t), p, Equal.sym(Fl.Step, Fl.State.step(bs, t), z, q)))}

def Ends(+bs: List<&2, Fl.Block>, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), -z: Fl.Frame -> Ac.Fs() -> Fl.Step) -> Type:
  @+e: Fl.Val -> A.Same(hs, e0, e) -> @+f: Fl.Frame -> @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, e, Ex.Below(js, f, fs)}) == z(f, fs) : Fl.Step}

def back.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +y: Fl.Val, a: Ends(bs, c, e0, hs, js, f => fs => Fl.Step.ret(bs, y, Con{f, fs})), b: Ends(bs, c, e0, hs, js, f => fs => Fl.Step.ret(bs, y, Con{f, fs}))) -> Twins(bs, 1n+n, c, e0, hs, js):
  +e => s => +u => t => +f => +fs => end.par(bs, n, Fl.State{c, e, Ex.Below(js, f, fs)}, Fl.State{c, u, Ex.Below(js, f, fs)}, Fl.Step.ret(bs, y, Con{f, fs}), a(e, s, f, fs), b(u, t, f, fs))

def stuck.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), a: Ends(bs, c, e0, hs, js, _ => _ => Fl.Step.stuck{}), b: Ends(bs, c, e0, hs, js, _ => _ => Fl.Step.stuck{})) -> Twins(bs, 1n+n, c, e0, hs, js):
  +e => s => +u => t => +f => +fs => end.par(bs, n, Fl.State{c, e, Ex.Below(js, f, fs)}, Fl.State{c, u, Ex.Below(js, f, fs)}, Fl.Step.stuck{}, a(e, s, f, fs), b(u, t, f, fs))

def wrong.one(+bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), a: Ends(bs, c, e0, hs, js, _ => _ => Fl.Step.wrong{}), b: Ends(bs, c, e0, hs, js, _ => _ => Fl.Step.wrong{})) -> Twins(bs, 1n+n, c, e0, hs, js):
  +e => s => +u => t => +f => +fs => end.par(bs, n, Fl.State{c, e, Ex.Below(js, f, fs)}, Fl.State{c, u, Ex.Below(js, f, fs)}, Fl.Step.wrong{}, a(e, s, f, fs), b(u, t, f, fs))

def Later(+bs: List<&2, Fl.Block>, +n: Nat) -> Type:
  @+c: Fl.Code -> @+e0: Fl.Val -> @+hs: Nc.Holes() -> @+js: Ac.Fs() -> Ac.Sees(c, hs) -> Twins(bs, n, c, e0, hs, js)

# What the step of c does, from the lemmas on codes. They are functions, and each run needs them: so each part is taken by itself
def Does(+bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val) -> Type:
  Ac.Instr(bs, c, hs, e0, c0 => k0 => Ac.Good(Ac.Want.free{hs}, c0, k0))

def by.act(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, i: Does(bs, c, hs, e0)) -> Ac.Act:
  (o, _) = i
  o

def by.ok(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, i: Does(bs, c, hs, e0)) -> Ac.Act.ok(by.act(bs, c, hs, e0, i), c0 => k0 => Ac.Good(Ac.Want.free{hs}, c0, k0)):
  (_, r) = i
  (q, _) = r
  q

def by.eq(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, i: Does(bs, c, hs, e0)) -> On.ActEq(by.act(bs, c, hs, e0, i), bs, c, hs, e0):
  (_, r) = i
  (_, g) = r
  g

def to.out(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, -js: Ac.Fs(), i: Ex.Leaves(bs, c, hs, e0, js)) -> Ex.Out:
  (o, _) = i
  o

def to.eq(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, -js: Ac.Fs(), i: Ex.Leaves(bs, c, hs, e0, js)) -> On.OutEq(to.out(bs, c, hs, e0, js, i), bs, c, hs, e0, js):
  (_, g) = i
  g

def push.one(m: A.MV(), +bs: List<&2, Fl.Block>, +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +v: {Fl.Atom.vals(e0, as) == m : A.MV()},
  +t: A.T(Nc.Atoms.are_there(as, hs)), q: Ac.Sees(d, hs), ih: Later(bs, n)) -> Twins(bs, 1n+n, Fl.Code.push{g, as, d}, e0, hs, js):
  match m:
    case Some{+ws}:
      next.one(bs, n, Fl.Code.push{g, as, d}, e0, hs, js, d, e0, hs, Con{Fl.Frame{g, ws}, js}, ih(d, e0, hs, Con{Fl.Frame{g, ws}, js}, q),
        +e => s => +f => +fs => On.push.comes(bs, g, as, d, e0, ws, e, hs, js, f, fs, v, s, t),
        +e => s => +f => +fs => On.push.comes(bs, g, as, d, e0, ws, e, hs, js, f, fs, v, s, t))
    case None{}:
      wrong.one(bs, n, Fl.Code.push{g, as, d}, e0, hs, js, +e => s => +f => +fs => On.push.wrong(bs, g, as, d, e0, e, hs, Ex.Below(js, f, fs), v, s, t), +e => s => +f => +fs => On.push.wrong(bs, g, as, d, e0, e, hs, Ex.Below(js, f, fs), v, s, t))

def act.one(o: Ac.Act, +bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), q: Ac.Act.ok(o, c0 => k0 => Ac.Good(Ac.Want.free{hs}, c0, k0)), a: On.ActEq(o, bs, c, hs, e0), b: On.ActEq(o, bs, c, hs, e0), ih: Later(bs, n)) ->
  Twins(bs, 1n+n, c, e0, hs, js):
  match o q:
    case Ac.Act.stay{+c2} q2:
      next.one(bs, n, c, e0, hs, js, c2, e0, hs, js, ih(c2, e0, hs, js, q2), +e => s => +f => +fs => On.stay.comes(bs, c, c2, hs, e0, js, a, e, s, f, fs), +e => s => +f => +fs => On.stay.comes(bs, c, c2, hs, e0, js, b, e, s, f, fs))
    case Ac.Act.bind{+c2, +vs} q2:
      next.one(bs, n, c, e0, hs, js, c2, Fl.Val.append(e0, vs), hs, js, ih(c2, Fl.Val.append(e0, vs), hs, js, q2), +e => s => +f => +fs => On.bind.comes(bs, c, c2, vs, hs, e0, js, a, e, s, f, fs), +e => s => +f => +fs => On.bind.comes(bs, c, c2, vs, hs, e0, js, b, e, s, f, fs))
    case Ac.Act.stuck{} _:
      stuck.one(bs, n, c, e0, hs, js, +e => s => +f => +fs => a(e, s, Ex.Below(js, f, fs)), +e => s => +f => +fs => b(e, s, Ex.Below(js, f, fs)))
    case Ac.Act.wrong{} _:
      wrong.one(bs, n, c, e0, hs, js, +e => s => +f => +fs => a(e, s, Ex.Below(js, f, fs)), +e => s => +f => +fs => b(e, s, Ex.Below(js, f, fs)))

def out.of(o: Ex.Out, +bs: List<&2, Fl.Block>, +n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), a: On.OutEq(o, bs, c, hs, e0, js), b: On.OutEq(o, bs, c, hs, e0, js), ih: Later(bs, n)) -> Twins(bs, 1n+n, c, e0, hs, js):
  match o:
    case Ex.Out.on{+c2, +e2, +js2}:
      next.one(bs, n, c, e0, hs, js, c2, e2, Nil{}, js2, ih(c2, e2, Nil{}, js2, On.sees.nil(c2)), +e => s => +f => +fs => (e2, (A.same.refl(Nil{}, e2), a(e, s, f, fs))), +e => s => +f => +fs => (e2, (A.same.refl(Nil{}, e2), b(e, s, f, fs))))
    case Ex.Out.back{+y}:
      back.one(bs, n, c, e0, hs, js, y, a, b)
    case Ex.Out.stuck{}:
      stuck.one(bs, n, c, e0, hs, js, a, b)
    case Ex.Out.wrong{}:
      wrong.one(bs, n, c, e0, hs, js, a, b)

# the next step of c, and then the rest
def step.one(+bs: List<&2, Fl.Block>, +l: Nat, c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +q: Ac.Sees(c, hs), ih: Later(bs, l)) -> Twins(bs, 1n+l, c, e0, hs, js):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      (+t, +r) = q
      push.one(Fl.Atom.vals(e0, as), bs, l, g, as, d, e0, hs, js, {==}, t, r, ih)
    case Fl.Code.op{+o, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.op{o, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.op{o, d}, t, r)), bs, l, Fl.Code.op{o, d}, e0, hs, js, by.ok(bs, Fl.Code.op{o, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.op{o, d}, t, r)), by.eq(bs, Fl.Code.op{o, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.op{o, d}, t, r)), by.eq(bs, Fl.Code.op{o, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.op{o, d}, t, r)), ih)
    case Fl.Code.open{+a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.open{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.open{a, d}, t, r)), bs, l, Fl.Code.open{a, d}, e0, hs, js, by.ok(bs, Fl.Code.open{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.open{a, d}, t, r)), by.eq(bs, Fl.Code.open{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.open{a, d}, t, r)), by.eq(bs, Fl.Code.open{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.open{a, d}, t, r)), ih)
    case Fl.Code.split{+z, +a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.split{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.split{z, a, d}, t, r)), bs, l, Fl.Code.split{z, a, d}, e0, hs, js, by.ok(bs, Fl.Code.split{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.split{z, a, d}, t, r)), by.eq(bs, Fl.Code.split{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.split{z, a, d}, t, r)), by.eq(bs, Fl.Code.split{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.split{z, a, d}, t, r)), ih)
    case Fl.Code.unpair{+a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.unpair{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.unpair{a, d}, t, r)), bs, l, Fl.Code.unpair{a, d}, e0, hs, js, by.ok(bs, Fl.Code.unpair{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.unpair{a, d}, t, r)), by.eq(bs, Fl.Code.unpair{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.unpair{a, d}, t, r)), by.eq(bs, Fl.Code.unpair{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.unpair{a, d}, t, r)), ih)
    case Fl.Code.pair{+z, +a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.pair{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.pair{z, a, d}, t, r)), bs, l, Fl.Code.pair{z, a, d}, e0, hs, js, by.ok(bs, Fl.Code.pair{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.pair{z, a, d}, t, r)), by.eq(bs, Fl.Code.pair{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.pair{z, a, d}, t, r)), by.eq(bs, Fl.Code.pair{z, a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.pair{z, a, d}, t, r)), ih)
    case Fl.Code.data{+a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.data{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.data{a, d}, t, r)), bs, l, Fl.Code.data{a, d}, e0, hs, js, by.ok(bs, Fl.Code.data{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.data{a, d}, t, r)), by.eq(bs, Fl.Code.data{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.data{a, d}, t, r)), by.eq(bs, Fl.Code.data{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.data{a, d}, t, r)), ih)
    case Fl.Code.rfl{+a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.rfl{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.rfl{a, d}, t, r)), bs, l, Fl.Code.rfl{a, d}, e0, hs, js, by.ok(bs, Fl.Code.rfl{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.rfl{a, d}, t, r)), by.eq(bs, Fl.Code.rfl{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.rfl{a, d}, t, r)), by.eq(bs, Fl.Code.rfl{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.rfl{a, d}, t, r)), ih)
    case Fl.Code.mat{+a, +k, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.mat{a, k, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.mat{a, k, h, m}, t, r)), bs, l, Fl.Code.mat{a, k, h, m}, e0, hs, js, by.ok(bs, Fl.Code.mat{a, k, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.mat{a, k, h, m}, t, r)), by.eq(bs, Fl.Code.mat{a, k, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.mat{a, k, h, m}, t, r)), by.eq(bs, Fl.Code.mat{a, k, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.mat{a, k, h, m}, t, r)), ih)
    case Fl.Code.norm{+a, +d}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.norm{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.norm{a, d}, t, r)), bs, l, Fl.Code.norm{a, d}, e0, hs, js, by.ok(bs, Fl.Code.norm{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.norm{a, d}, t, r)), by.eq(bs, Fl.Code.norm{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.norm{a, d}, t, r)), by.eq(bs, Fl.Code.norm{a, d}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.norm{a, d}, t, r)), ih)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.arm{a, k, n, h, o, m}, t, r)), bs, l, Fl.Code.arm{a, k, n, h, o, m}, e0, hs, js, by.ok(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.arm{a, k, n, h, o, m}, t, r)), by.eq(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.arm{a, k, n, h, o, m}, t, r)), by.eq(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.arm{a, k, n, h, o, m}, t, r)), ih)
    case Fl.Code.more{+a, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.more{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.more{a, h, m}, t, r)), bs, l, Fl.Code.more{a, h, m}, e0, hs, js, by.ok(bs, Fl.Code.more{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.more{a, h, m}, t, r)), by.eq(bs, Fl.Code.more{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.more{a, h, m}, t, r)), by.eq(bs, Fl.Code.more{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.more{a, h, m}, t, r)), ih)
    case Fl.Code.num{+z, +a, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.num{z, a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.num{z, a, h, m}, t, r)), bs, l, Fl.Code.num{z, a, h, m}, e0, hs, js, by.ok(bs, Fl.Code.num{z, a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.num{z, a, h, m}, t, r)), by.eq(bs, Fl.Code.num{z, a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.num{z, a, h, m}, t, r)), by.eq(bs, Fl.Code.num{z, a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.num{z, a, h, m}, t, r)), ih)
    case Fl.Code.len{+a, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.len{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.len{a, h, m}, t, r)), bs, l, Fl.Code.len{a, h, m}, e0, hs, js, by.ok(bs, Fl.Code.len{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.len{a, h, m}, t, r)), by.eq(bs, Fl.Code.len{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.len{a, h, m}, t, r)), by.eq(bs, Fl.Code.len{a, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.len{a, h, m}, t, r)), ih)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.test{z, a, b, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.test{z, a, b, h, m}, t, r)), bs, l, Fl.Code.test{z, a, b, h, m}, e0, hs, js, by.ok(bs, Fl.Code.test{z, a, b, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.test{z, a, b, h, m}, t, r)), by.eq(bs, Fl.Code.test{z, a, b, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.test{z, a, b, h, m}, t, r)), by.eq(bs, Fl.Code.test{z, a, b, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.test{z, a, b, h, m}, t, r)), ih)
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.at{a, n, i, h, m}, t, r)), bs, l, Fl.Code.at{a, n, i, h, m}, e0, hs, js, by.ok(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.at{a, n, i, h, m}, t, r)), by.eq(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.at{a, n, i, h, m}, t, r)), by.eq(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.at{a, n, i, h, m}, t, r)), ih)
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}:
      (+t, +r) = q
      act.one(by.act(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.put{a, n, i, x, h, m}, t, r)), bs, l, Fl.Code.put{a, n, i, x, h, m}, e0, hs, js, by.ok(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.put{a, n, i, x, h, m}, t, r)), by.eq(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.put{a, n, i, x, h, m}, t, r)), by.eq(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, Ac.inner(bs, hs, e0, Ac.Want.free{hs}, Fl.Code.put{a, n, i, x, h, m}, t, r)), ih)
    case Fl.Code.ret{+a}:
      out.of(to.out(bs, Fl.Code.ret{a}, hs, e0, js, Ex.ret.leaves(bs, hs, e0, js, a, q)), bs, l, Fl.Code.ret{a}, e0, hs, js, to.eq(bs, Fl.Code.ret{a}, hs, e0, js, Ex.ret.leaves(bs, hs, e0, js, a, q)), to.eq(bs, Fl.Code.ret{a}, hs, e0, js, Ex.ret.leaves(bs, hs, e0, js, a, q)), ih)
    case Fl.Code.eval{+a}:
      out.of(to.out(bs, Fl.Code.eval{a}, hs, e0, js, Ex.eval.leaves(bs, hs, e0, js, a, q)), bs, l, Fl.Code.eval{a}, e0, hs, js, to.eq(bs, Fl.Code.eval{a}, hs, e0, js, Ex.eval.leaves(bs, hs, e0, js, a, q)), to.eq(bs, Fl.Code.eval{a}, hs, e0, js, Ex.eval.leaves(bs, hs, e0, js, a, q)), ih)
    case Fl.Code.app{+z, +a, +b}:
      out.of(to.out(bs, Fl.Code.app{z, a, b}, hs, e0, js, Ex.app.leaves(bs, hs, e0, js, z, a, b, q)), bs, l, Fl.Code.app{z, a, b}, e0, hs, js, to.eq(bs, Fl.Code.app{z, a, b}, hs, e0, js, Ex.app.leaves(bs, hs, e0, js, z, a, b, q)), to.eq(bs, Fl.Code.app{z, a, b}, hs, e0, js, Ex.app.leaves(bs, hs, e0, js, z, a, b, q)), ih)
    case Fl.Code.apply{+z, +a, +b}:
      out.of(to.out(bs, Fl.Code.apply{z, a, b}, hs, e0, js, Ex.apply.leaves(bs, hs, e0, js, z, a, b, q)), bs, l, Fl.Code.apply{z, a, b}, e0, hs, js, to.eq(bs, Fl.Code.apply{z, a, b}, hs, e0, js, Ex.apply.leaves(bs, hs, e0, js, z, a, b, q)), to.eq(bs, Fl.Code.apply{z, a, b}, hs, e0, js, Ex.apply.leaves(bs, hs, e0, js, z, a, b, q)), ih)
    case Fl.Code.jump{+f, +as}:
      out.of(to.out(bs, Fl.Code.jump{f, as}, hs, e0, js, Ex.jump.leaves(bs, hs, e0, js, f, as, q)), bs, l, Fl.Code.jump{f, as}, e0, hs, js, to.eq(bs, Fl.Code.jump{f, as}, hs, e0, js, Ex.jump.leaves(bs, hs, e0, js, f, as, q)), to.eq(bs, Fl.Code.jump{f, as}, hs, e0, js, Ex.jump.leaves(bs, hs, e0, js, f, as, q)), ih)
    case Fl.Code.min{+a, +b}:
      out.of(to.out(bs, Fl.Code.min{a, b}, hs, e0, js, Ex.min.leaves(bs, hs, e0, js, a, b, q)), bs, l, Fl.Code.min{a, b}, e0, hs, js, to.eq(bs, Fl.Code.min{a, b}, hs, e0, js, Ex.min.leaves(bs, hs, e0, js, a, b, q)), to.eq(bs, Fl.Code.min{a, b}, hs, e0, js, Ex.min.leaves(bs, hs, e0, js, a, b, q)), ih)
    case Fl.Code.stuck{}:
      out.of(to.out(bs, Fl.Code.stuck{}, hs, e0, js, On.stuck.leaves(bs, hs, e0, js)), bs, l, Fl.Code.stuck{}, e0, hs, js, to.eq(bs, Fl.Code.stuck{}, hs, e0, js, On.stuck.leaves(bs, hs, e0, js)), to.eq(bs, Fl.Code.stuck{}, hs, e0, js, On.stuck.leaves(bs, hs, e0, js)), ih)

# the call at the end of a block does not look into a hole
def tail.same(c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +fs: Ac.Fs(), q: Ac.Sees(c, hs), +s: A.Same(hs, e, u)) -> {Ss.Tail.call(Fl.State{c, e, fs}) == Ss.Tail.call(Fl.State{c, u, fs}) : Maybe<&2, Ss.Call>}:
  match c q:
    case Fl.Code.ret{+a} t:
      Equal.cong(A.MV(), Maybe<&2, Ss.Call>, z => Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, fs), z), Fl.Atom.val(e, a), Fl.Atom.val(u, a), Te.atom.same(hs, e, u, a, s, t))
    case Fl.Code.eval{+a} t:
      Equal.cong(A.MV(), Maybe<&2, Ss.Call>, z => Maybe.map(&2, Fl.Val, Ss.Call, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), z), Fl.Atom.val(e, a), Fl.Atom.val(u, a), Te.atom.same(hs, e, u, a, s, t))
    case Fl.Code.jump{+f, +as} t:
      Equal.cong(A.MV(), Maybe<&2, Ss.Call>, z => Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, z), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), Te.atoms.same(hs, e, u, as, s, t))
    case Fl.Code.app{+d, +a, +b} +t:
      %Te.atom.same(hs, e, u, a, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.App.call(d, g, z, fs))) == Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(u, b), z => Ss.App.call(d, g, z, fs))) : Maybe<&2, Ss.Call>}
      %Te.atom.same(hs, e, u, b, s, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.App.call(d, g, z, fs))) == Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.App.call(d, g, z, fs))) : Maybe<&2, Ss.Call>}
      {==}
    case Fl.Code.apply{+d, +a, +b} +t:
      %Te.atom.same(hs, e, u, a, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{d, g, xs, fs}, Fl.Atom.val(e, b))) == Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{d, g, xs, fs}, Fl.Atom.val(u, b))) : Maybe<&2, Ss.Call>}
      %Te.atom.same(hs, e, u, b, s, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{d, g, xs, fs}, Fl.Atom.val(e, b))) == Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{d, g, xs, fs}, _)) : Maybe<&2, Ss.Call>}
      {==}
    case Fl.Code.min{+a, +b} +t:
      %Te.atom.same(hs, e, u, a, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) == Maybe.bind(&2, Fl.Val, Ss.Call, _, x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(u, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) : Maybe<&2, Ss.Call>}
      %Te.atom.same(hs, e, u, b, s, K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)) : {Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) == Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a), x => Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) : Maybe<&2, Ss.Call>}
      {==}
    case Fl.Code.push{_, _, _} _:
      {==}
    case Fl.Code.op{_, _} _:
      {==}
    case Fl.Code.open{_, _} _:
      {==}
    case Fl.Code.split{_, _, _} _:
      {==}
    case Fl.Code.unpair{_, _} _:
      {==}
    case Fl.Code.pair{_, _, _} _:
      {==}
    case Fl.Code.data{_, _} _:
      {==}
    case Fl.Code.rfl{_, _} _:
      {==}
    case Fl.Code.mat{_, _, _, _} _:
      {==}
    case Fl.Code.norm{_, _} _:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.more{_, _, _} _:
      {==}
    case Fl.Code.num{_, _, _, _} _:
      {==}
    case Fl.Code.len{_, _, _} _:
      {==}
    case Fl.Code.test{_, _, _, _, _} _:
      {==}
    case Fl.Code.at{_, _, _, _, _} _:
      {==}
    case Fl.Code.put{_, _, _, _, _, _} _:
      {==}
    case Fl.Code.stuck{} _:
      {==}

# LEMMA: with other values in the holes a call whose code uses no hole goes the same way
def pair(+bs: List<&2, Fl.Block>, n: Nat, +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +q: Ac.Sees(c, hs)) -> Twins(bs, n, c, e0, hs, js):
  match n:
    case 0n:
      +e => +s => +u => +t => +f => +fs => Inr{(c, (e, (u, (Ex.Below(js, f, fs), ({==}, ({==}, Equal.trans(Maybe<&2, Ss.Call>, Ss.Tail.call(Fl.State{c, e, Ex.Below(js, f, fs)}), Ss.Tail.call(Fl.State{c, e0, Ex.Below(js, f, fs)}), Ss.Tail.call(Fl.State{c, u, Ex.Below(js, f, fs)}), Equal.sym(Maybe<&2, Ss.Call>, Ss.Tail.call(Fl.State{c, e0, Ex.Below(js, f, fs)}), Ss.Tail.call(Fl.State{c, e, Ex.Below(js, f, fs)}), tail.same(c, e0, e, hs, Ex.Below(js, f, fs), q, s)), tail.same(c, e0, u, hs, Ex.Below(js, f, fs), q, t))))))))}
    case 1n+(+p):
      step.one(bs, p, c, e0, hs, js, q, +c2 => +e2 => +hs2 => +js2 => q2 => pair(bs, p, c2, e2, hs2, js2, q2))
