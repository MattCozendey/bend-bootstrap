# The cut code comes to its call in few steps
# ============================================
#
# As cut_found.bend, whose text this is, with one fact more: the cut code takes at most as many steps to the call as it has instructions (Long). So one number is
# enough for all calls of a program, whatever the values and the frames are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/proofs/vals.bend as Vs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Native/proofs/scan.bend as Sc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/waits.bend as Ws
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../cut.bend as Cu
import ./cut_quiet.bend as Q
import ./cut_found.bend as F

# Where the cut code comes to
# ---------------------------

# how many instructions c has before it leaves its block, when it is a cut
def Long(c: Fl.Code) -> Nat:
  match c:
    case Fl.Code.op{_, d}:
      1n+Long(d)
    case Fl.Code.open{_, d}:
      1n+Long(d)
    case Fl.Code.split{_, _, d}:
      1n+Long(d)
    case Fl.Code.unpair{_, d}:
      1n+Long(d)
    case Fl.Code.pair{_, _, d}:
      1n+Long(d)
    case Fl.Code.data{_, d}:
      1n+Long(d)
    case Fl.Code.rfl{_, d}:
      1n+Long(d)
    case Fl.Code.norm{_, d}:
      1n+Long(d)
    case Fl.Code.push{_, _, _}:
      1n
    case _:
      0n

def Grows(-i: Fl.Code -> Fl.Code) -> Type:
  @+r: Fl.Code -> {Long(i(r)) == 1n+Long(r) : Nat}

def Found(+cs: F.Bs(), +c: Fl.Code, +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs()) -> Data:
  K.P2({F.Beside.js(b) == js : Ac.Fs()}, A.Ex(Nat, n => K.P2(A.T(Nat.is_le(n, Long(c))), {Fl.State.run(n, cs, Wa.St(c, v, fs)) == F.Stop(e, b, fs) : Fl.Step})))

def found.up(-cs: F.Bs(), -c: Fl.Code, -v: Fl.Val, -c2: Fl.Code, -w: Fl.Val, -e: Cu.End, -b: Nc.Beside, -js: Ac.Fs(), -fs: Ac.Fs(), z: {Long(c) == 1n+Long(c2) : Nat}, q: {Fl.State.step(cs, Fl.State{c, v, fs}) == Wa.St(c2, w, fs) : Fl.Step}, f: Found(cs, c2, w, e, b, js, fs)) ->
  Found(cs, c, v, e, b, js, fs):
  (x, (+n, (l, y))) = f
  (x, (1n+n, ((%Equal.sym(Nat, Long(c), 1n+Long(c2), z) : A.T(Nat.is_le(1n+n, _)); l), (%Equal.sym(Fl.Step, Fl.State.step(cs, Fl.State{c, v, fs}), Wa.St(c2, w, fs), q) : {Fl.State.run(n, cs, _) == F.Stop(e, b, fs) : Fl.Step}; y))))

# after m more steps
def Later(+m: Nat, +bs: F.Bs(), +cs: F.Bs(), +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs()) -> Type:
  @+c: Fl.Code -> @+h0: Nc.Holes() -> @+hs: Nc.Holes() -> @+v: Fl.Val -> @+r: Fl.Code -> Q.In(h0, hs) -> {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{r} : Maybe<&2, Fl.Code>} ->
    {Nc.Beside.find(m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()} -> Found(cs, r, v, e, b, js, fs)

def do.found(o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(),
  l: F.Do.long(o, v, n), f: {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, F.Do.step(o, d, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs), gr: Grows(i)) -> Found(cs, i(r), v, e, b, js, fs):
  match o:
    case F.Do.on{+w}:
      found.up(cs, i(r), v, r, w, e, b, js, fs, gr(r), f, ih(d, h0, hs, w, r, u, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : {Cu.Code.cut(d, _, h0, e) == Some{r} : Maybe<&2, Fl.Code>}; c), g))
    case F.Do.stuck{}:
      Wa.not.found(Found(cs, i(r), v, e, b, js, fs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), b, {==}, Wa.find.stuck(m, bs, hs), g)
    case F.Do.wrong{}:
      Wa.not.found(Found(cs, i(r), v, e, b, js, fs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(m, bs, hs), g)

def instr.go(+o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(),
  l: F.Do.long(o, v, n), +f: K.P2({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs), gr: Grows(i)) -> Found(cs, i(r), v, e, b, js, fs):
  do.found(o, i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, l, K.p2.snd({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, f), u, c,
    F.step.to(bs, Fl.State.step(bs, Fl.State{i(d), v, js}), F.Do.step(o, d, js), m, hs, b, K.p2.fst({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, f), g), ih, gr)

def instr.found(-i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs), gr: Grows(i)) -> Found(cs, i(r), v, e, b, js, fs):
  (+o, p) = x
  (l, f) = p
  instr.go(o, i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, l, f(bs, d, js, cs, r, fs), u, c, g, ih, gr)

# The code after it
# -----------------

def MC() -> Data:
  Maybe<&2, Fl.Code>

# the cut z of the next code gives the cut c2 of the whole
def map.found(z: MC(), -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  q: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == z : MC()}, c: {Maybe.map(&2, Fl.Code, Fl.Code, i, z) == Some{c2} : MC()}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()},
  ih: Later(m, bs, cs, e, b, js, fs), gr: Grows(i)) -> Found(cs, c2, v, e, b, js, fs):
  match z:
    case Some{+r}:
      %Equal.sym(Fl.Code, c2, i(r), K.some.inj(Fl.Code, c2, i(r), Equal.sym(MC(), Some{i(r)}, Some{c2}, c))) : Found(cs, _, v, e, b, js, fs)
      instr.found(i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, x, u, q, g, ih, gr)
    case None{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)

# an instruction that uses a value. t0, t: it is there with the holes h0, and with hs
def use.found(t0: Bool, t: Bool, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.bind(Nc.Holes.when(t0, h0), h => Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h, e), i) == Some{c2} : MC()},
  g: {Nc.Beside.or(None{}, Nc.Holes.when(t, hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs), gr: Grows(i)) -> Found(cs, c2, v, e, b, js, fs):
  match t0 t:
    case True{} True{}:
      map.found(Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e), i, n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, x, u, {==}, c, g, ih, gr)
    case True{} False{}:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, g)
    case False{} True{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)
    case False{} False{}:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, g)

def in.both(+h0: Nc.Holes(), +hs: Nc.Holes(), +n: Nat, u: Q.In(h0, hs)) -> Q.In(Con{n, h0}, Con{n, hs}):
  K.and.i(Bool.or(Nc.Holes.has(Con{n, hs}, n), Nc.Holes.has(Con{n, hs}, n)), Cv.Under(h0, Con{n, hs}, Con{n, hs}),
    (%Equal.sym(Bool, Nc.Holes.has(Con{n, hs}, n), True{}, Cv.has.first(n, hs)) : A.T(Bool.or(_, Nc.Holes.has(Con{n, hs}, n))); {==}), Q.in.wide(h0, hs, n, u))

# t0, t: the operation has its values with h0, and with hs. z: it makes a cell
def op.found(t0: Bool, t: Bool, z: Bool, +o: Fl.Op, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), w: A.T(t) -> A.T(t0),
  c: {Cu.Code.bind(Nc.Op.holes.if(t0, z, Fl.Val.length(v), h0), h => Cu.Code.cut(d, 1n+Fl.Val.length(v), h, e), r => Fl.Code.op{o, r}) == Some{c2} : MC()},
  g: {Nc.Beside.or(None{}, Nc.Op.holes.if(t, z, Fl.Val.length(v), hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match t0 t z:
    case True{} True{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.op.instr(o, v), u, {==}, c, g, ih, +z0 => {==})
    case True{} True{} False{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.op.instr(o, v), u, {==}, c, g, ih, +z0 => {==})
    case True{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, Con{Fl.Val.length(v), hs}, v, e, b, js, fs, F.op.instr(o, v), Q.in.wide(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih, +z0 => {==})
    case True{} False{} False{}:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, g)
    case False{} True{} True{}:
      K.ff(Found(cs, c2, v, e, b, js, fs), w({==}))
    case False{} True{} False{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)
    case False{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), Con{Fl.Val.length(v), h0}, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, Con{Fl.Val.length(v), h0}, Con{Fl.Val.length(v), hs}, v, e, b, js, fs, F.op.instr(o, v), in.both(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih, +z0 => {==})
    case False{} False{} False{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)

# The push
# --------

def last.quiet(s: Nc.Reads, h: A.T(Cu.Reads.is_last(s))) -> Q.Quiet(s):
  match s:
    case Nc.Reads{True{}, True{}, Nil{}}:
      ({==}, {==})
    case Nc.Reads{True{}, True{}, Con{+x, +ws}}:
      K.ff(Q.Quiet(Nc.Reads{True{}, True{}, Con{x, ws}}), h)
    case Nc.Reads{True{}, False{}, +ws}:
      K.ff(Q.Quiet(Nc.Reads{True{}, False{}, ws}), h)
    case Nc.Reads{False{}, True{}, +ws}:
      K.ff(Q.Quiet(Nc.Reads{False{}, True{}, ws}), h)
    case Nc.Reads{False{}, False{}, +ws}:
      K.ff(Q.Quiet(Nc.Reads{False{}, False{}, ws}), h)

def here.found(e: Cu.End, +cs: F.Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +ws: Fl.Val, +js: Ac.Fs(), +fs: Ac.Fs(), q: {Fl.Atom.vals(v, as) == Some{ws} : A.MV()}) ->
  Found(cs, Cu.End.code(e, g, as, d), v, e, Nc.Beside{d, v, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, js, fs):
  match e:
    case Cu.End.value{}:
      ({==}, (1n, ({==}, (%Equal.sym(A.MV(), Fl.Atom.vals(v, as), Some{ws}, q) :
        {Fl.Step.with(_, us => Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{Fl.Frame{g, us}, fs})) ==
          Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{Fl.Frame{g, ws}, fs}) : Fl.Step}; {==}))))
    case Cu.End.call{}:
      ({==}, (0n, (K.le.of_zero(Long(d)), {==})))

def push.found(ok: Bool, vs: A.MV(), +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs),
  +l: A.T(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{}))), q: {Fl.Atom.vals(v, as) == vs : A.MV()}, h: {Re.Pushed(ok, vs, m, bs, g, as, d, v, hs, js) == Some{b} : Wa.MB()}) -> Found(cs, Cu.End.code(e, g, as, d), v, e, b, js, fs):
  match ok vs:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, v, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : Found(cs, Cu.End.code(e, g, as, d), v, e, _, js, fs)
      here.found(e, cs, g, as, d, hs, v, ws, js, fs, q)
    case False{} Some{+ws}:
      Q.nil.not(Found(cs, Cu.End.code(e, g, as, d), v, e, b, js, fs), Ws.Of(b), (%Q.quiet(d, h0, hs, u, Fl.Val.length(v), last.quiet(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{}), l)) : Ws.Listed(Ws.Of(b), _);
        Ws.find.lists(m, bs, d, hs, v, Con{Fl.Frame{g, ws}, js}, b, h, Nil{})))
    case True{} None{}:
      Wa.not.found(Found(cs, Cu.End.code(e, g, as, d), v, e, b, js, fs), Re.Pushed(True{}, None{}, m, bs, g, as, d, v, hs, js), Re.Pushed(True{}, None{}, m, bs, g, as, d, v, hs, js), b, {==}, Re.pushed.none(True{}, m, bs, g, as, d, v, hs, js), h)
    case False{} None{}:
      Wa.not.found(Found(cs, Cu.End.code(e, g, as, d), v, e, b, js, fs), Re.Pushed(False{}, None{}, m, bs, g, as, d, v, hs, js), Re.Pushed(False{}, None{}, m, bs, g, as, d, v, hs, js), b, {==}, Re.pushed.none(False{}, m, bs, g, as, d, v, hs, js), h)

def last.found(z: Bool, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs),
  +l: {Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})) == z : Bool}, c: {Cu.Code.when(z, Cu.End.code(e, g, as, d)) == Some{c2} : MC()}, h: {Re.Pushed(Re.Is.b(d, v, hs), Fl.Atom.vals(v, as), m, bs, g, as, d, v, hs, js) == Some{b} : Wa.MB()}) ->
  Found(cs, c2, v, e, b, js, fs):
  match z:
    case True{}:
      %K.some.inj(Fl.Code, Cu.End.code(e, g, as, d), c2, c) : Found(cs, _, v, e, b, js, fs)
      push.found(Re.Is.b(d, v, hs), Fl.Atom.vals(v, as), m, bs, cs, g, as, d, h0, hs, v, e, b, js, fs, u, l, {==}, h)
    case False{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)

# The walk
# --------

def code.found(c: Fl.Code, +m: Nat, +bs: F.Bs(), +cs: F.Bs(), +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match c:
    case Fl.Code.op{+o, +d}:
      op.found(Nc.Op.is_there(o, h0), Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, u, +t => Cv.op.cover(o, hs, hs, h0, u, t, t), q, h, ih)
    case Fl.Code.push{+g, +as, +d}:
      last.found(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})), m, bs, cs, g, as, d, c2, h0, hs, v, e, b, js, fs, u, {==}, q, h)
    case Fl.Code.open{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.open{a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.open.instr(a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.split{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.split{z, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.split.instr(z, a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.unpair{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.unpair{a, r}, 3n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.unpair.instr(a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.pair{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.pair{z, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.pair.instr(z, a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.data{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.data{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.data.instr(a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.rfl{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.rfl{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.rfl.instr(a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.norm{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.norm{a, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, F.norm.instr(a, v), u, q, h, ih, +z0 => {==})
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, q)

# b: found from c with the holes hs. c2: the cut of c with h0
def found(k: Nat, +bs: F.Bs(), +cs: F.Bs(), +c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  h: {Nc.Beside.find(k, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}) -> Found(cs, c2, v, e, b, js, fs):
  match k:
    case 0n:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, h)
    case 1n+(+m):
      code.found(c, m, bs, cs, h0, hs, v, c2, e, b, js, fs, u, q, h, +d => +i0 => +ks => +w => +r => +u2 => q2 => h2 => found(m, bs, cs, d, i0, ks, w, r, e, b, js, fs, u2, q2, h2))
