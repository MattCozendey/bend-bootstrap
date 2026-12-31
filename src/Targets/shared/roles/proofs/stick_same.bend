# A frame that gets stuck, with other values in the holes
# =======================================================
#
# Step.sticks (Pair/role.bend) runs a code that has nothing in its holes. FACT same: with any values there, and on any frames, the code gets
# stuck too. Or it gets wrong before, when a cell takes a value for a hole that is no term.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../Pair/role.bend as Ro

def Bs() -> Data:
  List<&2, Fl.Block>

def Sticks(+k: Nat, +bs: Bs(), +s: Fl.Step, +hs: Nc.Holes()) -> Data:
  A.T(Ro.Step.sticks(k, bs, s, hs))

# it gets wrong, or it gets stuck in the same way
def Same(+k: Nat, +bs: Bs(), +hs: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs()) -> Type:
  Either<A.Ex(Nat, n => {Fl.State.run(n, bs, Wa.St(c, u, js)) == Fl.Step.wrong{} : Fl.Step}), Sticks(k, bs, Wa.St(c, u, js), hs)>

# after m more steps
def Later(+m: Nat, +bs: Bs()) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+u: Fl.Val -> @+js: Ac.Fs() -> @+js2: Ac.Fs() -> A.Same(hs, e, u) -> Sticks(m, bs, Wa.St(c, e, js), hs) -> Same(m, bs, hs, c, u, js2)

def sticks.stuck(m: Nat, +bs: Bs(), +hs: Nc.Holes()) -> Sticks(m, bs, Fl.Step.stuck{}, hs):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sticks.wrong(m: Nat, +bs: Bs(), +hs: Nc.Holes()) -> {Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def not.sticks(-G: Type, -x: Bool, -y: Bool, e: {x == y : Bool}, n: {y == False{} : Bool}, h: A.T(x)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, x, False{}, Equal.sym(Bool, x, True{}, h), Equal.trans(Bool, x, y, False{}, e, n)))

def on(-x: Bool, -y: Bool, e: {x == y : Bool}, h: A.T(x)) -> A.T(y):
  Equal.trans(Bool, y, x, True{}, Equal.sym(Bool, x, y, e), h)

def same.up(+m: Nat, +bs: Bs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +u2: Fl.Val, +js2: Ac.Fs(),
  f: {Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs) == Ro.Step.sticks(m, bs, Wa.St(c2, u2, js2), hs2) : Bool}, w: {Fl.State.step(bs, Fl.State{c, u, js}) == Wa.St(c2, u2, js2) : Fl.Step}, h: Same(m, bs, hs2, c2, u2, js2)) -> Same(1n+m, bs, hs, c, u, js):
  match h:
    case Inl{x}:
      Inl{Wa.run.up(bs, Fl.State{c, u, js}, Wa.St(c2, u2, js2), Fl.Step.wrong{}, w, x)}
    case Inr{t}:
      Inr{Equal.trans(Bool, Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs), Ro.Step.sticks(m, bs, Wa.St(c2, u2, js2), hs2), True{}, f, t)}

# An instruction that uses no hole
# --------------------------------

def goes(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +t: A.T(Ac.Head(c, hs)), +e: Fl.Val, +js: Ac.Fs()) ->
  {Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs) : Bool}:
  match c:
    case Fl.Code.op{+o, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.op{o, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.push{+f, +as, +d}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.push{f, as, d}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, d}, e, js}), hs) : Bool}, t)
    case Fl.Code.open{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.open{a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.split{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.split{z, a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.unpair{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.unpair{a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.pair{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.pair{z, a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.data{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.data{a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.rfl{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.rfl{a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.mat{+a, +k, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.mat{a, k, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.norm{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.norm{a, d}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.arm{+a, +k, +n, +h, +o, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.arm{a, k, n, h, o, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.more{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.more{a, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.num{+z, +a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.num{z, a, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.test{+r, +a, +b, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.test{r, a, b, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.len{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.len{a, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.at{+a, +n, +i, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.at{a, n, i, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.put{+a, +n, +i, +x, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.put{a, n, i, x, h, w}, hs), True{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, w}, e, js}), hs3)) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, w}, e, js}), hs) : Bool}
      {==}
    case Fl.Code.ret{+a}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.ret{a}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js}), hs) : Bool}, t)
    case Fl.Code.eval{+a}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.eval{a}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, js}), hs) : Bool}, t)
    case Fl.Code.app{+z, +a, +b}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.app{z, a, b}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.app{z, a, b}, e, js}), hs) : Bool}, t)
    case Fl.Code.apply{+z, +a, +b}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.apply{z, a, b}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.apply{z, a, b}, e, js}), hs) : Bool}, t)
    case Fl.Code.jump{+f, +as}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.jump{f, as}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.jump{f, as}, e, js}), hs) : Bool}, t)
    case Fl.Code.min{+a, +b}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.min{a, b}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, js}), hs) : Bool}, t)
    case Fl.Code.stuck{}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.stuck{}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, js}), hs) : Bool}, t)

def sticks.act(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, q: {Wa.Does(bs, c, hs, e, t) == o : Ac.Act}, +u: Fl.Val, s: A.Same(hs, e, u), +js: Ac.Fs()) ->
  {Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs) == Ro.Step.sticks(m, bs, Ac.Act.step(o, u, js), hs) : Bool}:
  %Wa.does(bs, c, hs, e, t, o, q, u, s, js) : {Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs) == Ro.Step.sticks(m, bs, _, hs) : Bool}
  goes(c, m, bs, hs, t, u, js)

def act.same(o: Ac.Act, +m: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +t: A.T(Ac.Head(c, hs)), +q: {Wa.Does(bs, c, hs, e, t) == o : Ac.Act}, +s: A.Same(hs, e, u),
  h: Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> Same(1n+m, bs, hs, c, u, js2):
  match o:
    case Ac.Act.stay{+d}:
      same.up(m, bs, hs, hs, c, u, js2, d, u, js2, sticks.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, u, s, js2), Wa.does(bs, c, hs, e, t, Ac.Act.stay{d}, q, u, s, js2),
        ih(d, hs, e, u, js, js2, s, on(Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Wa.St(d, e, js), hs), sticks.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.bind{+d, +vs}:
      same.up(m, bs, hs, hs, c, u, js2, d, Fl.Val.append(u, vs), js2, sticks.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, u, s, js2), Wa.does(bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, u, s, js2),
        ih(d, hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs), js, js2, A.same.append(hs, e, u, vs, s),
          on(Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Wa.St(d, Fl.Val.append(e, vs), js), hs), sticks.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.stuck{}:
      Inr{Equal.trans(Bool, Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js2), hs), Ro.Step.sticks(m, bs, Fl.Step.stuck{}, hs), True{}, sticks.act(m, bs, c, hs, e, t, Ac.Act.stuck{}, q, u, s, js2), sticks.stuck(m, bs, hs))}
    case Ac.Act.wrong{}:
      not.sticks(Same(1n+m, bs, hs, c, u, js2), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), sticks.act(m, bs, c, hs, e, t, Ac.Act.wrong{}, q, e, A.same.refl(hs, e), js), sticks.wrong(m, bs, hs), h)

# A push
# ------

def Pushed(ok: Bool, m: A.MV(), +n: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> Bool:
  +m2 = m
  Ro.Holes.go(Nc.Beside.with(ok, m2, g, as, d, e, hs, js), Some{hs}, h => Ro.Step.sticks(n, bs, Fl.Step.with(m2, vs => Wa.St(d, e, Con{Fl.Frame{g, vs}, js})), h))

def pushed(+n: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +ok: Bool, +m: A.MV(),
  p: {Re.Is.b(d, e, hs) == ok : Bool}, q: {Fl.Atom.vals(e, as) == m : A.MV()}) ->
  {Ro.Step.sticks(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(ok, m, n, bs, g, as, d, e, hs, js) : Bool}:
  %p : {Ro.Step.sticks(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(_, m, n, bs, g, as, d, e, hs, js) : Bool}
  %q : {Ro.Step.sticks(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(Re.Is.b(d, e, hs), _, n, bs, g, as, d, e, hs, js) : Bool}
  {==}

# with no values the push is wrong, and before a B the walk stops
def pushed.none(ok: Bool, +n: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> {Pushed(ok, None{}, n, bs, g, as, d, e, hs, js) == False{} : Bool}:
  match ok:
    case True{}:
      sticks.wrong(n, bs, hs)
    case False{}:
      sticks.wrong(n, bs, hs)

def push.go(ok: Bool, +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ws: Fl.Val, +ws2: Fl.Val, +q2: {Fl.Atom.vals(u, as) == Some{ws2} : A.MV()},
  +s: A.Same(hs, e, u), +p: {Re.Is.b(d, e, hs) == ok : Bool}, h: A.T(Pushed(ok, Some{ws}, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.push{g, as, d}, u, js2):
  match ok:
    case True{}:
      K.ff(Same(1n+m, bs, hs, Fl.Code.push{g, as, d}, u, js2), h)
    case False{}:
      same.up(m, bs, hs, hs, Fl.Code.push{g, as, d}, u, js2, d, u, Con{Fl.Frame{g, ws2}, js2},
        pushed(m, bs, g, as, d, u, hs, js2, False{}, Some{ws2}, Re.same.b(d, e, u, hs, False{}, A.same.length(hs, e, u, s), p), q2), Re.push.on(bs, g, as, d, u, ws2, js2, q2),
        ih(d, hs, e, u, Con{Fl.Frame{g, ws}, js}, Con{Fl.Frame{g, ws2}, js2}, s, h))

def push.got(+m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ws: Fl.Val, w: Te.Got(Fl.Atom.vals(u, as)),
  +s: A.Same(hs, e, u), h: A.T(Pushed(Re.Is.b(d, e, hs), Some{ws}, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.push{g, as, d}, u, js2):
  (+ws2, q2) = w
  push.go(Re.Is.b(d, e, hs), m, bs, g, as, d, hs, e, u, js, js2, ws, ws2, q2, s, {==}, h, ih)

def push.same(v: A.MV(), +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u),
  +q: {Fl.Atom.vals(e, as) == v : A.MV()}, h: A.T(Pushed(Re.Is.b(d, e, hs), v, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.push{g, as, d}, u, js2):
  match v:
    case Some{+ws}:
      push.got(m, bs, g, as, d, hs, e, u, js, js2, ws, Re.vals.got(e, u, as, ws, A.same.length(hs, e, u, s), q), s, h, ih)
    case None{}:
      not.sticks(Same(1n+m, bs, hs, Fl.Code.push{g, as, d}, u, js2), Pushed(Re.Is.b(d, e, hs), None{}, m, bs, g, as, d, e, hs, js), Pushed(Re.Is.b(d, e, hs), None{}, m, bs, g, as, d, e, hs, js), {==}, pushed.none(Re.Is.b(d, e, hs), m, bs, g, as, d, e, hs, js), h)

# A cell with a hole in it
# ------------------------

def cell.sticks(+m: Nat, +bs: List<&2, Fl.Block>, +o: Fl.Op, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +n: Nat, +t: Fl.Step, l: {Fl.Val.length(e) == n : Nat},
  p: A.F(Nc.Op.is_there(o, hs)), c: A.T(Nc.Op.is_cell(o)), q: {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}) == t : Fl.Step}) ->
  {Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Ro.Step.sticks(m, bs, t, Con{n, hs}) : Bool}:
  %q : {Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Ro.Step.sticks(m, bs, _, Con{n, hs}) : Bool}
  %l : {Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{_, hs}) : Bool}
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, p) : {Ro.Holes.go(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) ==
    Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{Fl.Val.length(e), hs}) : Bool}
  %Equal.sym(Bool, Nc.Op.is_cell(o), True{}, c) : {Ro.Holes.go(None{}, Nc.Op.holes.if(False{}, _, Fl.Val.length(e), hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) ==
    Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{Fl.Val.length(e), hs}) : Bool}
  {==}

def cell.go(fu: Bool, +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, +x: Fl.Val, +hw: {Fl.Op.run(o, u) == Some{x} : A.MV()}, +s: A.Same(hs, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +q: {Fl.Op.is_fine(o, u) == fu : Bool}, h: Sticks(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2):
  match fu:
    case True{}:
      same.up(m, bs, hs, Con{Fl.Val.length(e), hs}, Fl.Code.op{o, d}, u, js2, d, Fl.Val.append(u, A.One(x)), js2,
        cell.sticks(m, bs, o, d, u, hs, js2, Fl.Val.length(e), Re.Cell(True{}, Some{x}, d, u, js2), Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), p, c, Re.cell.step(bs, o, d, u, js2, True{}, Some{x}, q, hw)),
        Re.cell.step(bs, o, d, u, js2, True{}, Some{x}, q, hw), ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(x)), js, js2, A.same.cell(hs, e, u, v, x, s), h))
    case False{}:
      Inl{Wa.run.up(bs, Fl.State{Fl.Code.op{o, d}, u, js2}, Fl.Step.wrong{}, Fl.Step.wrong{}, Re.cell.step(bs, o, d, u, js2, False{}, Some{x}, q, hw), (0n, {==}))}

def cell.got(+m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, w: Te.Got(Fl.Op.run(o, u)), +s: A.Same(hs, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  h: Sticks(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2):
  (+x, hw) = w
  cell.go(Fl.Op.is_fine(o, u), m, bs, o, d, hs, e, u, js, js2, v, x, hw, s, p, c, {==}, h, ih)

def cell.same(fe: Bool, me: A.MV(), +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +r: {Fl.Op.run(o, e) == me : A.MV()}, h: Sticks(m, bs, Re.Cell(fe, me, d, e, js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2):
  match fe me:
    case True{} Some{+v}:
      cell.got(m, bs, o, d, hs, e, u, js, js2, v, Te.cell.got(e, u, o, v, A.same.length(hs, e, u, s), c, r), s, p, c, h, ih)
    case True{} None{}:
      not.sticks(Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} Some{+v}:
      not.sticks(Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} None{}:
      not.sticks(Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)

# The walk
# --------

def stops(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +t: A.F(Ac.Head(c, hs)), n: A.T(Re.Stops(c))) -> {Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs) == False{} : Bool}:
  match c:
    case Fl.Code.op{+o, +d}:
      %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == False{} : Bool}
      %Equal.sym(Bool, Nc.Op.is_cell(o), False{}, K.not.t(Nc.Op.is_cell(o), n)) : {Ro.Holes.go(None{}, Nc.Op.holes.if(False{}, _, Fl.Val.length(e), hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.push{+f, +as, +d}:
      K.ff({Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.push{f, as, d}, e, js), hs) == False{} : Bool}, n)
    case Fl.Code.open{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.open{a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.split{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.split{z, a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.unpair{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.unpair{a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.pair{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.pair{z, a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.data{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.data{a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.rfl{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.rfl{a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.mat{+a, +k, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.mat{a, k, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.norm{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.norm{a, d}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.arm{+a, +k, +n1, +h, +o, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.arm{a, k, n1, h, o, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n1, h, o, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.more{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.more{a, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.num{+z, +a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.num{z, a, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.test{+r, +a, +b, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.test{r, a, b, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.len{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.len{a, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.at{+a, +n1, +i, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.at{a, n1, i, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n1, i, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.put{+a, +n1, +i, +x, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.put{a, n1, i, x, h, w}, hs), False{}, t) : {Ro.Holes.go(None{}, Nc.Holes.when(_, hs), hs3 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n1, i, x, h, w}, e, js}), hs3)) == False{} : Bool}
      {==}
    case Fl.Code.ret{+a}:
      {==}
    case Fl.Code.eval{+a}:
      {==}
    case Fl.Code.app{+z, +a, +b}:
      {==}
    case Fl.Code.apply{+z, +a, +b}:
      {==}
    case Fl.Code.jump{+f, +as}:
      {==}
    case Fl.Code.min{+a, +b}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def plain.same(t: Bool, +m: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +q: {Ac.Head(c, hs) == t : Bool}, n: A.T(Re.Stops(c)), +s: A.Same(hs, e, u),
  h: Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> Same(1n+m, bs, hs, c, u, js2):
  match t:
    case True{}:
      act.same(Wa.Does(bs, c, hs, e, q), m, bs, c, hs, e, u, js, js2, q, {==}, s, h, ih)
    case False{}:
      not.sticks(Same(1n+m, bs, hs, c, u, js2), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), {==}, stops(c, m, bs, hs, e, js, q, n), h)

def op.same(t: Bool, cell: Bool, +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +q: {Nc.Op.is_there(o, hs) == t : Bool}, +c: {Nc.Op.is_cell(o) == cell : Bool}, +s: A.Same(hs, e, u),
  h: Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), ih: Later(m, bs)) -> Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2):
  match t cell:
    case True{} True{}:
      act.same(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, h, ih)
    case True{} False{}:
      act.same(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, h, ih)
    case False{} True{}:
      cell.same(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, o, d, hs, e, u, js, js2, s, q, c, {==},
        on(Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Ro.Step.sticks(m, bs, Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), Con{Fl.Val.length(e), hs}),
          cell.sticks(m, bs, o, d, e, hs, js, Fl.Val.length(e), Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), {==}, q, c, Re.cell.step(bs, o, d, e, js, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==})), h), ih)
    case False{} False{}:
      not.sticks(Same(1n+m, bs, hs, Fl.Code.op{o, d}, u, js2), Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), {==},
        stops(Fl.Code.op{o, d}, m, bs, hs, e, js, q, (%Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : A.T(Bool.not(_)); {==})), h)

def code.same(c: Fl.Code, +m: Nat, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), h: Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> Same(1n+m, bs, hs, c, u, js2):
  match c:
    case Fl.Code.op{+o, +d}:
      op.same(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), m, bs, o, d, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.push{+g0, +as, +d}:
      push.same(Fl.Atom.vals(e, as), m, bs, g0, as, d, hs, e, u, js, js2, s, {==}, h, ih)
    case Fl.Code.open{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.open{x0, x1}, hs), m, bs, Fl.Code.open{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.split{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.split{x0, x1, x2}, hs), m, bs, Fl.Code.split{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.unpair{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.unpair{x0, x1}, hs), m, bs, Fl.Code.unpair{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.pair{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.pair{x0, x1, x2}, hs), m, bs, Fl.Code.pair{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.data{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.data{x0, x1}, hs), m, bs, Fl.Code.data{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.rfl{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.rfl{x0, x1}, hs), m, bs, Fl.Code.rfl{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      plain.same(Ac.Head(Fl.Code.mat{x0, x1, x2, x3}, hs), m, bs, Fl.Code.mat{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.norm{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.norm{x0, x1}, hs), m, bs, Fl.Code.norm{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.same(Ac.Head(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.more{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.more{x0, x1, x2}, hs), m, bs, Fl.Code.more{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      plain.same(Ac.Head(Fl.Code.num{x0, x1, x2, x3}, hs), m, bs, Fl.Code.num{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      plain.same(Ac.Head(Fl.Code.test{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.test{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.len{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.len{x0, x1, x2}, hs), m, bs, Fl.Code.len{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      plain.same(Ac.Head(Fl.Code.at{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.at{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.same(Ac.Head(Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.ret{+x0}:
      plain.same(Ac.Head(Fl.Code.ret{x0}, hs), m, bs, Fl.Code.ret{x0}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.eval{+x0}:
      plain.same(Ac.Head(Fl.Code.eval{x0}, hs), m, bs, Fl.Code.eval{x0}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.app{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.app{x0, x1, x2}, hs), m, bs, Fl.Code.app{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.apply{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.apply{x0, x1, x2}, hs), m, bs, Fl.Code.apply{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.jump{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.jump{x0, x1}, hs), m, bs, Fl.Code.jump{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.min{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.min{x0, x1}, hs), m, bs, Fl.Code.min{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, h, ih)
    case Fl.Code.stuck{}:
      plain.same(Ac.Head(Fl.Code.stuck{}, hs), m, bs, Fl.Code.stuck{}, hs, e, u, js, js2, {==}, {==}, s, h, ih)

# FACT: a code that gets stuck with e gets stuck with u, on all frames, or it gets wrong before
def same(k: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), h: Sticks(k, bs, Wa.St(c, e, js), hs)) -> Same(k, bs, hs, c, u, js2):
  match k:
    case 0n:
      K.ff(Same(0n, bs, hs, c, u, js2), h)
    case 1n+(+m):
      code.same(c, m, bs, hs, e, u, js, js2, s, h, +c2 => +hs2 => +e2 => +u2 => +ks => +ks2 => s2 => h2 => same(m, bs, c2, hs2, e2, u2, ks, ks2, s2, h2))

def ends.next(b: Wa.MB(), z: Maybe<&2, Nc.Holes()>, +m: Nat, +bs: Bs(), +s: Fl.State, h: A.T(Ro.Holes.go(b, z, h1 => Ro.Step.sticks(m, bs, Fl.State.step(bs, s), h1))),
  ih: @+h1: Nc.Holes() -> Sticks(m, bs, Fl.State.step(bs, s), h1) -> A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.State.step(bs, s)) == Fl.Step.stuck{} : Fl.Step})) -> A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.stuck{} : Fl.Step}):
  match b z:
    case None{} Some{+h1}:
      Wa.run.up(bs, s, Fl.State.step(bs, s), Fl.Step.stuck{}, {==}, ih(h1)(h))
    case None{} None{}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.stuck{} : Fl.Step}), h)
    case Some{+x} Some{+h1}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.stuck{} : Fl.Step}), h)
    case Some{+x} None{}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.stuck{} : Fl.Step}), h)

# FACT: such a code comes to the end stuck
def ends(k: Nat, +bs: Bs(), s: Fl.Step, +hs: Nc.Holes(), h: Sticks(k, bs, s, hs)) -> A.Ex(Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.stuck{} : Fl.Step}):
  match k s:
    case 0n Fl.Step.stuck{}:
      (0n, {==})
    case 0n Fl.Step.next{+t}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{t}) == Fl.Step.stuck{} : Fl.Step}), h)
    case 0n Fl.Step.done{+v}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.done{v}) == Fl.Step.stuck{} : Fl.Step}), h)
    case 0n Fl.Step.wrong{}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.wrong{}) == Fl.Step.stuck{} : Fl.Step}), h)
    case 1n+(+m) Fl.Step.stuck{}:
      (0n, {==})
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      ends.next(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), m, bs, Fl.State{c, e, js}, h, +hs2 => t => ends(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs2, t))
    case 1n+(+m) Fl.Step.done{+v}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.done{v}) == Fl.Step.stuck{} : Fl.Step}), h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.ff(A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.wrong{}) == Fl.Step.stuck{} : Fl.Step}), h)
