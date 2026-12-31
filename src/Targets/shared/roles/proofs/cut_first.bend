# The call that a cut offers comes after the first push
# =====================================================
#
# b: the call that Beside.find finds from the code c with the holes hs. The code c has a cut with fewer holes. FACT found: then the frame of b is the
# one that c pushes first (Push.of). The same walk as in cut_found.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/waits.bend as Ws
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../cut.bend as Cu
import ./cut_quiet.bend as Q
import ./cut_found.bend as F

def Bs() -> Data:
  List<&2, Fl.Block>

# the frame that the code pushes first, with no branch before it
def Push.of(c: Fl.Code) -> Maybe<&2, Nt.Fn>:
  match c:
    case Fl.Code.push{g, _, _}:
      Some{g}
    case Fl.Code.op{_, d}:
      Push.of(d)
    case Fl.Code.open{_, d}:
      Push.of(d)
    case Fl.Code.split{_, _, d}:
      Push.of(d)
    case Fl.Code.unpair{_, d}:
      Push.of(d)
    case Fl.Code.pair{_, _, d}:
      Push.of(d)
    case Fl.Code.data{_, d}:
      Push.of(d)
    case Fl.Code.rfl{_, d}:
      Push.of(d)
    case Fl.Code.norm{_, d}:
      Push.of(d)
    case _:
      None{}

def Beside.fn(b: Nc.Beside) -> Nt.Fn:
  match b:
    case Nc.Beside{_, _, _, Fl.Frame{g, _}, _, _}:
      g

# g is the frame that some block with a cut pushes first
def Offers(+bs: Bs(), +g: Nt.Fn) -> Data:
  A.Ex(Nt.Fn, f => A.Ex(Nat, n => A.Ex(Fl.Code, c => A.Ex(Fl.Code, r =>
    K.P2({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, K.P2({Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{r} : F.MC()}, {Push.of(c) == Some{g} : Maybe<&2, Nt.Fn>}))))))

def First(+c: Fl.Code, +b: Nc.Beside) -> Data:
  {Push.of(c) == Some{Beside.fn(b)} : Maybe<&2, Nt.Fn>}

# after m more steps
def Later(+m: Nat, +bs: Bs(), +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs()) -> Type:
  @+c: Fl.Code -> @+h0: Nc.Holes() -> @+hs: Nc.Holes() -> @+v: Fl.Val -> @+r: Fl.Code -> Q.In(h0, hs) -> {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{r} : Maybe<&2, Fl.Code>} ->
    {Nc.Beside.find(m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()} -> First(c, b)

def do.first(o: F.Do, +n: Nat, +m: Nat, +bs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(),
  l: F.Do.long(o, v, n), u: Q.In(h0, hs), c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : F.MC()}, g: {Nc.Beside.find(m, bs, F.Do.step(o, d, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(d, b):
  match o:
    case F.Do.on{+w}:
      ih(d, h0, hs, w, r, u, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : {Cu.Code.cut(d, _, h0, e) == Some{r} : F.MC()}; c), g)
    case F.Do.stuck{}:
      Wa.not.found(First(d, b), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), b, {==}, Wa.find.stuck(m, bs, hs), g)
    case F.Do.wrong{}:
      Wa.not.found(First(d, b), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(m, bs, hs), g)

def instr.go(+o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(),
  l: F.Do.long(o, v, n), f: K.P2({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : F.MC()}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(d, b):
  (p, _) = f
  do.first(o, n, m, bs, d, r, h0, hs, v, e, b, js, l, u, c, F.step.to(bs, Fl.State.step(bs, Fl.State{i(d), v, js}), F.Do.step(o, d, js), m, hs, b, p, g), ih)

def instr.found(-i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : F.MC()}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(d, b):
  (+o, p) = x
  (l, f) = p
  instr.go(o, i, n, m, bs, d, r, h0, hs, v, e, b, js, l, f(bs, d, js, bs, d, js), u, c, g, ih)

def map.found(z: F.MC(), -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  q: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == z : F.MC()}, c: {Maybe.map(&2, Fl.Code, Fl.Code, i, z) == Some{c2} : F.MC()}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()},
  ih: Later(m, bs, e, b, js)) -> First(d, b):
  match z:
    case Some{+r}:
      instr.found(i, n, m, bs, d, r, h0, hs, v, e, b, js, x, u, q, g, ih)
    case None{}:
      K.none.some(Fl.Code, First(d, b), c2, c)

def use.found(t0: Bool, t: Bool, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.bind(Nc.Holes.when(t0, h0), h => Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h, e), i) == Some{c2} : F.MC()},
  g: {Nc.Beside.or(None{}, Nc.Holes.when(t, hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(d, b):
  match t0 t:
    case True{} True{}:
      map.found(Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e), i, n, m, bs, d, c2, h0, hs, v, e, b, js, x, u, {==}, c, g, ih)
    case True{} False{}:
      K.none.some(Nc.Beside, First(d, b), b, g)
    case False{} True{}:
      K.none.some(Fl.Code, First(d, b), c2, c)
    case False{} False{}:
      K.none.some(Nc.Beside, First(d, b), b, g)

def op.found(t0: Bool, t: Bool, z: Bool, +o: Fl.Op, +m: Nat, +bs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +u: Q.In(h0, hs), w: A.T(t) -> A.T(t0),
  c: {Cu.Code.bind(Nc.Op.holes.if(t0, z, Fl.Val.length(v), h0), h => Cu.Code.cut(d, 1n+Fl.Val.length(v), h, e), r => Fl.Code.op{o, r}) == Some{c2} : F.MC()},
  g: {Nc.Beside.or(None{}, Nc.Op.holes.if(t, z, Fl.Val.length(v), hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(d, b):
  match t0 t z:
    case True{} True{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, d, c2, h0, hs, v, e, b, js, F.op.instr(o, v), u, {==}, c, g, ih)
    case True{} True{} False{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, d, c2, h0, hs, v, e, b, js, F.op.instr(o, v), u, {==}, c, g, ih)
    case True{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, d, c2, h0, Con{Fl.Val.length(v), hs}, v, e, b, js, F.op.instr(o, v), Q.in.wide(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih)
    case True{} False{} False{}:
      K.none.some(Nc.Beside, First(d, b), b, g)
    case False{} True{} True{}:
      K.ff(First(d, b), w({==}))
    case False{} True{} False{}:
      K.none.some(Fl.Code, First(d, b), c2, c)
    case False{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), Con{Fl.Val.length(v), h0}, e), r => Fl.Code.op{o, r}, 1n, m, bs, d, c2, Con{Fl.Val.length(v), h0}, Con{Fl.Val.length(v), hs}, v, e, b, js, F.op.instr(o, v), F.in.both(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih)
    case False{} False{} False{}:
      K.none.some(Fl.Code, First(d, b), c2, c)

def push.found(ok: Bool, vs: A.MV(), +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +u: Q.In(h0, hs),
  +l: A.T(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{}))), q: {Fl.Atom.vals(v, as) == vs : A.MV()}, h: {Re.Pushed(ok, vs, m, bs, g, as, d, v, hs, js) == Some{b} : Wa.MB()}) -> First(Fl.Code.push{g, as, d}, b):
  match ok vs:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, v, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : First(Fl.Code.push{g, as, d}, _)
      {==}
    case False{} Some{+ws}:
      Q.nil.not(First(Fl.Code.push{g, as, d}, b), Ws.Of(b), (%Q.quiet(d, h0, hs, u, Fl.Val.length(v), F.last.quiet(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{}), l)) : Ws.Listed(Ws.Of(b), _);
        Ws.find.lists(m, bs, d, hs, v, Con{Fl.Frame{g, ws}, js}, b, h, Nil{})))
    case True{} None{}:
      Wa.not.found(First(Fl.Code.push{g, as, d}, b), Re.Pushed(True{}, None{}, m, bs, g, as, d, v, hs, js), Re.Pushed(True{}, None{}, m, bs, g, as, d, v, hs, js), b, {==}, Re.pushed.none(True{}, m, bs, g, as, d, v, hs, js), h)
    case False{} None{}:
      Wa.not.found(First(Fl.Code.push{g, as, d}, b), Re.Pushed(False{}, None{}, m, bs, g, as, d, v, hs, js), Re.Pushed(False{}, None{}, m, bs, g, as, d, v, hs, js), b, {==}, Re.pushed.none(False{}, m, bs, g, as, d, v, hs, js), h)

def last.found(z: Bool, +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +u: Q.In(h0, hs),
  +l: {Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})) == z : Bool}, c: {Cu.Code.when(z, Cu.End.code(e, g, as, d)) == Some{c2} : F.MC()}, h: {Re.Pushed(Re.Is.b(d, v, hs), Fl.Atom.vals(v, as), m, bs, g, as, d, v, hs, js) == Some{b} : Wa.MB()}) ->
  First(Fl.Code.push{g, as, d}, b):
  match z:
    case True{}:
      push.found(Re.Is.b(d, v, hs), Fl.Atom.vals(v, as), m, bs, g, as, d, h0, hs, v, e, b, js, u, l, {==}, h)
    case False{}:
      K.none.some(Fl.Code, First(Fl.Code.push{g, as, d}, b), c2, c)

def code.found(c: Fl.Code, +m: Nat, +bs: Bs(), +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : F.MC()},
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, e, b, js)) -> First(c, b):
  match c:
    case Fl.Code.op{+o, +d}:
      op.found(Nc.Op.is_there(o, h0), Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, m, bs, d, c2, h0, hs, v, e, b, js, u, +t => Cv.op.cover(o, hs, hs, h0, u, t, t), q, h, ih)
    case Fl.Code.push{+g, +as, +d}:
      last.found(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})), m, bs, g, as, d, c2, h0, hs, v, e, b, js, u, {==}, q, h)
    case Fl.Code.open{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.open{a, r}, 2n, m, bs, d, c2, h0, hs, v, e, b, js, F.open.instr(a, v), u, q, h, ih)
    case Fl.Code.split{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.split{z, a, r}, 2n, m, bs, d, c2, h0, hs, v, e, b, js, F.split.instr(z, a, v), u, q, h, ih)
    case Fl.Code.unpair{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.unpair{a, r}, 3n, m, bs, d, c2, h0, hs, v, e, b, js, F.unpair.instr(a, v), u, q, h, ih)
    case Fl.Code.pair{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.pair{z, a, r}, 2n, m, bs, d, c2, h0, hs, v, e, b, js, F.pair.instr(z, a, v), u, q, h, ih)
    case Fl.Code.data{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.data{a, r}, 0n, m, bs, d, c2, h0, hs, v, e, b, js, F.data.instr(a, v), u, q, h, ih)
    case Fl.Code.rfl{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.rfl{a, r}, 0n, m, bs, d, c2, h0, hs, v, e, b, js, F.rfl.instr(a, v), u, q, h, ih)
    case Fl.Code.norm{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.norm{a, r}, 1n, m, bs, d, c2, h0, hs, v, e, b, js, F.norm.instr(a, v), u, q, h, ih)
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, First(c, b), c2, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, First(c, b), c2, q)

# FACT: b: found from c with the holes hs. c2: the cut of c with h0
def found(k: Nat, +bs: Bs(), +c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : F.MC()},
  h: {Nc.Beside.find(k, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}) -> First(c, b):
  match k:
    case 0n:
      K.none.some(Nc.Beside, First(c, b), b, h)
    case 1n+(+m):
      code.found(c, m, bs, h0, hs, v, c2, e, b, js, u, q, h, +d => +i0 => +ks => +w => +r => +u2 => q2 => h2 => found(m, bs, d, i0, ks, w, r, e, b, js, u2, q2, h2))

# The frame of a place
# --------------------

def start(ok: Bool, +k: Nat, +bs: Bs(), +n: Nat, +c: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +r: Fl.Code, +b: Nc.Beside, +u: Q.In([0n], hs), +q: {Nat.is_eq(n, Fl.Val.length(v)) == ok : Bool},
  +t: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{r} : F.MC()}, h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, v, Nil{}), hs) == Some{b} : Wa.MB()}) -> First(c, b):
  match ok:
    case True{}:
      found(k, bs, c, [0n], hs, v, r, Cu.End.call{}, b, Nil{}, u, (%K.eq.nat(n, Fl.Val.length(v), q) : {Cu.Code.cut(c, _, [0n], Cu.End.call{}) == Some{r} : F.MC()}; t), h)
    case False{}:
      Wa.not.found(First(c, b), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

# FACT: b comes after the frame f, whose block has a cut
def offers(+k: Nat, +bs: Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +r: Fl.Code, +vs: Fl.Val, +x: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, u: Q.In([0n], hs),
  +d: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +t: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{r} : F.MC()}, h: {Nc.Beside.find(k, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), hs) == Some{b} : Wa.MB()}) ->
  Offers(bs, Beside.fn(b)):
  (f, (n, (c, (r, (d, (t, start(Nat.is_eq(n, Fl.Val.length(Fl.Val.con{x, vs})), k, bs, n, c, hs, Fl.Val.con{x, vs}, r, b, u, {==}, t,
    (%d : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, Nil{}), hs) == Some{b} : Wa.MB()}; h))))))))
