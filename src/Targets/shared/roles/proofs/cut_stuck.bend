# The cut of a frame that gets stuck
# =================================
#
# The code c gets stuck before its call beside, with the holes hs (Step.sticks of Pair/role.bend). The cut c2 was made with fewer holes h0, and
# there is a cut with hs too. FACT stuck: then the cut gets stuck. Without a cut with hs this is false: the code after the push can use a hole of
# hs, so Step.sticks goes on after the push and can get stuck there, but the cut comes to the hook.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_offer.bend as Of
import ./cut_quiet.bend as Q
import ./stick_same.bend as S

def Bs() -> Data:
  List<&2, Fl.Block>

def MC() -> Data:
  Maybe<&2, Fl.Code>

def Stuck(+cs: Bs(), +c: Fl.Code, +v: Fl.Val, +fs: Ac.Fs()) -> Data:
  A.Ex(Nat, n => {Fl.State.run(n, cs, Wa.St(c, v, fs)) == Fl.Step.stuck{} : Fl.Step})

# after m more steps
def Later(+m: Nat, +bs: Bs(), +cs: Bs(), +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs()) -> Type:
  @+c: Fl.Code -> @+h0: Nc.Holes() -> @+hs: Nc.Holes() -> @+v: Fl.Val -> @+r: Fl.Code -> Q.In(h0, hs) -> {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{r} : MC()} -> A.T(Of.is.cut(c, Fl.Val.length(v), hs, e)) ->
    S.Sticks(m, bs, Wa.St(c, v, js), hs) -> Stuck(cs, r, v, fs)

def do.stuck(o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(),
  +l: F.Do.long(o, v, n), f: {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : MC()}, z: A.T(Of.is.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e)), g: S.Sticks(m, bs, F.Do.step(o, d, js), hs), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, i(r), v, fs):
  match o:
    case F.Do.on{+w}:
      F.run.up(cs, Fl.State{i(r), v, fs}, Wa.St(r, w, fs), Fl.Step.stuck{}, f, ih(d, h0, hs, w, r, u, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : {Cu.Code.cut(d, _, h0, e) == Some{r} : MC()}; c),
        (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : A.T(Of.is.cut(d, _, hs, e)); z), g))
    case F.Do.stuck{}:
      F.run.up(cs, Fl.State{i(r), v, fs}, Fl.Step.stuck{}, Fl.Step.stuck{}, f, (0n, {==}))
    case F.Do.wrong{}:
      S.not.sticks(Stuck(cs, i(r), v, fs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), {==}, S.sticks.wrong(m, bs, hs), g)

def step.to(-bs: Bs(), -s: Fl.Step, -t: Fl.Step, -m: Nat, -hs: Nc.Holes(), e: {s == t : Fl.Step}, g: S.Sticks(m, bs, s, hs)) -> S.Sticks(m, bs, t, hs):
  %e : S.Sticks(m, bs, _, hs)
  g

def instr.go(+o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(),
  +l: F.Do.long(o, v, n), +f: K.P2({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : MC()}, z: A.T(Of.is.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e)), g: S.Sticks(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, i(r), v, fs):
  do.stuck(o, i, n, m, bs, cs, d, r, h0, hs, v, e, js, fs, l, K.p2.snd({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, f), u, c, z,
    step.to(bs, Fl.State.step(bs, Fl.State{i(d), v, js}), F.Do.step(o, d, js), m, hs, K.p2.fst({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == F.Do.step(o, r, fs) : Fl.Step}, f), g), ih)

def instr.stuck(-i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : MC()}, z: A.T(Of.is.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e)), g: S.Sticks(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, i(r), v, fs):
  (+o, p) = x
  (l, f) = p
  instr.go(o, i, n, m, bs, cs, d, r, h0, hs, v, e, js, fs, l, f(bs, d, js, cs, r, fs), u, c, z, g, ih)

# The code after it
# -----------------

# the cut y of the next code gives the cut c2 of the whole
def map.stuck(y: MC(), -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  q: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == y : MC()}, c: {Maybe.map(&2, Fl.Code, Fl.Code, i, y) == Some{c2} : MC()}, z: A.T(Maybe.is_some(&2, Fl.Code, Maybe.map(&2, Fl.Code, Fl.Code, i, Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e)))),
  g: S.Sticks(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, c2, v, fs):
  match y:
    case Some{+r}:
      %Equal.sym(Fl.Code, c2, i(r), K.some.inj(Fl.Code, c2, i(r), Equal.sym(MC(), Some{i(r)}, Some{c2}, c))) : Stuck(cs, _, v, fs)
      instr.stuck(i, n, m, bs, cs, d, r, h0, hs, v, e, js, fs, x, u, q, Equal.trans(Bool, Of.is.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e), Maybe.is_some(&2, Fl.Code, Maybe.map(&2, Fl.Code, Fl.Code, i, Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e))), True{},
        Of.map.some(Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), hs, e), i), z), g, ih)
    case None{}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, c)

# an instruction that uses a value. t0, t: it is there with the holes h0, and with hs
def use.stuck(t0: Bool, t: Bool, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), x: F.Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.bind(Nc.Holes.when(t0, h0), h => Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h, e), i) == Some{c2} : MC()}, z: A.T(Maybe.is_some(&2, Fl.Code, Cu.Code.bind(Nc.Holes.when(t, hs), h => Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h, e), i))),
  g: A.T(Ro.Holes.go(None{}, Nc.Holes.when(t, hs), h => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), h))), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, c2, v, fs):
  match t0 t:
    case True{} True{}:
      map.stuck(Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e), i, n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, x, u, {==}, c, z, g, ih)
    case True{} False{}:
      K.ff(Stuck(cs, c2, v, fs), g)
    case False{} True{}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, c)
    case False{} False{}:
      K.ff(Stuck(cs, c2, v, fs), g)

# t0, t: the operation has its values with h0, and with hs. z: it makes a cell
def op.stuck(t0: Bool, t: Bool, z: Bool, +o: Fl.Op, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), w: A.T(t) -> A.T(t0),
  c: {Cu.Code.bind(Nc.Op.holes.if(t0, z, Fl.Val.length(v), h0), h => Cu.Code.cut(d, 1n+Fl.Val.length(v), h, e), r => Fl.Code.op{o, r}) == Some{c2} : MC()}, y: A.T(Maybe.is_some(&2, Fl.Code, Cu.Code.bind(Nc.Op.holes.if(t, z, Fl.Val.length(v), hs), h => Cu.Code.cut(d, 1n+Fl.Val.length(v), h, e), r => Fl.Code.op{o, r}))),
  g: A.T(Ro.Holes.go(None{}, Nc.Op.holes.if(t, z, Fl.Val.length(v), hs), h => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, v, js}), h))), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, c2, v, fs):
  match t0 t z:
    case True{} True{} True{}:
      map.stuck(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.op.instr(o, v), u, {==}, c, y, g, ih)
    case True{} True{} False{}:
      map.stuck(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.op.instr(o, v), u, {==}, c, y, g, ih)
    case True{} False{} True{}:
      map.stuck(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, Con{Fl.Val.length(v), hs}, v, e, js, fs, F.op.instr(o, v), Q.in.wide(h0, hs, Fl.Val.length(v), u), {==}, c, y, g, ih)
    case True{} False{} False{}:
      K.ff(Stuck(cs, c2, v, fs), g)
    case False{} True{} True{}:
      K.ff(Stuck(cs, c2, v, fs), w({==}))
    case False{} True{} False{}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, c)
    case False{} False{} True{}:
      map.stuck(Cu.Code.cut(d, 1n+Fl.Val.length(v), Con{Fl.Val.length(v), h0}, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, Con{Fl.Val.length(v), h0}, Con{Fl.Val.length(v), hs}, v, e, js, fs, F.op.instr(o, v), F.in.both(h0, hs, Fl.Val.length(v), u), {==}, c, y, g, ih)
    case False{} False{} False{}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, c)

# The push
# --------

# there is a cut with hs, so the push is before a B with hs, and Step.sticks ends there
def push.not(vs: A.MV(), -G: Type, +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +js: Ac.Fs(), h: A.T(S.Pushed(True{}, vs, m, bs, g, as, d, v, hs, js))) -> G:
  match vs:
    case Some{+ws}:
      K.ff(G, h)
    case None{}:
      S.not.sticks(G, Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), {==}, S.sticks.wrong(m, bs, hs), h)

def is.when(b: Bool, -c: Fl.Code, z: A.T(Maybe.is_some(&2, Fl.Code, Cu.Code.when(b, c)))) -> A.T(b):
  match b:
    case True{}:
      z
    case False{}:
      z

def last.is(s: Nc.Reads, h: A.T(Cu.Reads.is_last(s))) -> {Nc.Reads.is_beside(s) == True{} : Bool}:
  match s:
    case Nc.Reads{True{}, True{}, +ws}:
      {==}
    case Nc.Reads{True{}, False{}, +ws}:
      h
    case Nc.Reads{False{}, True{}, +ws}:
      h
    case Nc.Reads{False{}, False{}, +ws}:
      h

def push.stuck(-G: Type, +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +js: Ac.Fs(), +e: Cu.End, z: A.T(Of.is.cut(Fl.Code.push{g, as, d}, Fl.Val.length(v), hs, e)), h: S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, v, js), hs)) -> G:
  push.not(Fl.Atom.vals(v, as), G, m, bs, g, as, d, hs, v, js, S.on(Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, v, js), hs), S.Pushed(True{}, Fl.Atom.vals(v, as), m, bs, g, as, d, v, hs, js),
    S.pushed(m, bs, g, as, d, v, hs, js, True{}, Fl.Atom.vals(v, as), last.is(Nc.Code.scan(d, Fl.Val.length(v), hs, Nil{}), is.when(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), hs, Nil{})), Cu.End.code(e, g, as, d), z)), {==}), h))

# The walk
# --------

def code.stuck(c: Fl.Code, +m: Nat, +bs: Bs(), +cs: Bs(), +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  z: A.T(Of.is.cut(c, Fl.Val.length(v), hs, e)), h: S.Sticks(1n+m, bs, Wa.St(c, v, js), hs), ih: Later(m, bs, cs, e, js, fs)) -> Stuck(cs, c2, v, fs):
  match c:
    case Fl.Code.op{+o, +d}:
      op.stuck(Nc.Op.is_there(o, h0), Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, m, bs, cs, d, c2, h0, hs, v, e, js, fs, u, +t => Cv.op.cover(o, hs, hs, h0, u, t, t), q, z, h, ih)
    case Fl.Code.push{+g, +as, +d}:
      push.stuck(Stuck(cs, c2, v, fs), m, bs, g, as, d, hs, v, js, e, z, h)
    case Fl.Code.open{+a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.open{a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.open.instr(a, v), u, q, z, h, ih)
    case Fl.Code.split{+z1, +a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.split{z1, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.split.instr(z1, a, v), u, q, z, h, ih)
    case Fl.Code.unpair{+a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.unpair{a, r}, 3n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.unpair.instr(a, v), u, q, z, h, ih)
    case Fl.Code.pair{+z1, +a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.pair{z1, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.pair.instr(z1, a, v), u, q, z, h, ih)
    case Fl.Code.data{+a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.data{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.data.instr(a, v), u, q, z, h, ih)
    case Fl.Code.rfl{+a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.rfl{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.rfl.instr(a, v), u, q, z, h, ih)
    case Fl.Code.norm{+a, +d}:
      use.stuck(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.norm{a, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, js, fs, F.norm.instr(a, v), u, q, z, h, ih)
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Stuck(cs, c2, v, fs), c2, q)

# FACT: c2: the cut of c with h0. There is a cut with hs too, and with these holes c gets stuck: so does the cut, on all frames
def stuck(k: Nat, +bs: Bs(), +cs: Bs(), +c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  z: A.T(Of.is.cut(c, Fl.Val.length(v), hs, e)), h: S.Sticks(k, bs, Wa.St(c, v, js), hs)) -> Stuck(cs, c2, v, fs):
  match k:
    case 0n:
      K.ff(Stuck(cs, c2, v, fs), h)
    case 1n+(+m):
      code.stuck(c, m, bs, cs, h0, hs, v, c2, e, js, fs, u, q, z, h, +d => +i0 => +ks => +w => +r => +u2 => q2 => z2 => h2 => stuck(m, bs, cs, d, i0, ks, w, r, e, js, fs, u2, q2, z2, h2))
