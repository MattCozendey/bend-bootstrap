# The cut code comes to the call that the law offers
# =================================================
#
# b: the call that Beside.find finds from the code c with the holes hs. The cut of c was made with fewer holes. Then b
# starts after the push at the cut, and the cut code comes there with the same values, on any frames.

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

def Bs() -> Data:
  List<&2, Fl.Block>

# One instruction with one next code
# ----------------------------------

# what it does, whatever its next code and the frames are (two at once). w: the values after it
type Do is Data:
  Do.on{w: Fl.Val}
  Do.stuck{}
  Do.wrong{}

def Do.step(o: Do, d: Fl.Code, fs: Ac.Fs()) -> Fl.Step:
  match o:
    case Do.on{w}:
      Wa.St(d, w, fs)
    case Do.stuck{}:
      Fl.Step.stuck{}
    case Do.wrong{}:
      Fl.Step.wrong{}

# it binds n values
def Do.long(o: Do, +v: Fl.Val, +n: Nat) -> Data:
  match o:
    case Do.on{+w}:
      {Fl.Val.length(w) == Nat.add(n, Fl.Val.length(v)) : Nat}
    case _:
      Unit

def Does(-k: Bs() -> Fl.Code -> Ac.Fs() -> Fl.Step, +v: Fl.Val, +n: Nat) -> Type:
  Sigma<Do, o => Do.long(o, v, n) & (@+bs: Bs() -> @+d: Fl.Code -> @+fs: Ac.Fs() -> @+cs: Bs() -> @+r: Fl.Code -> @+gs: Ac.Fs() -> K.P2({k(bs)(d)(fs) == Do.step(o, d, fs) : Fl.Step}, {k(cs)(r)(gs) == Do.step(o, r, gs) : Fl.Step}))>

def stuck(+v: Fl.Val, +n: Nat) -> Does(bs => d => fs => Fl.Step.stuck{}, v, n):
  (Do.stuck{}, (Unit{}, +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def wrong(+v: Fl.Val, +n: Nat) -> Does(bs => d => fs => Fl.Step.wrong{}, v, n):
  (Do.wrong{}, (Unit{}, +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def stay(+v: Fl.Val) -> Does(bs => d => fs => Wa.St(d, v, fs), v, 0n):
  (Do.on{v}, ({==}, +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def one(+v: Fl.Val, +x: Fl.Val) -> Does(bs => d => fs => Wa.St(d, Fl.Val.snoc(v, x), fs), v, 1n):
  (Do.on{Fl.Val.snoc(v, x)}, (Vs.length.snoc(v, x), +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def two.length(+v: Fl.Val, +x: Fl.Val, +y: Fl.Val) -> {Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(v, x), y)) == 2n+Fl.Val.length(v) : Nat}:
  Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(v, x), y)), 1n+Fl.Val.length(Fl.Val.snoc(v, x)), 2n+Fl.Val.length(v), Vs.length.snoc(Fl.Val.snoc(v, x), y),
    Equal.cong(Nat, Nat, i => 1n+i, Fl.Val.length(Fl.Val.snoc(v, x)), 1n+Fl.Val.length(v), Vs.length.snoc(v, x)))

def two(+v: Fl.Val, +x: Fl.Val, +y: Fl.Val) -> Does(bs => d => fs => Wa.St(d, Fl.Val.snoc(Fl.Val.snoc(v, x), y), fs), v, 2n):
  (Do.on{Fl.Val.snoc(Fl.Val.snoc(v, x), y)}, (two.length(v, x, y), +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def three(+v: Fl.Val, +x: Fl.Val, +y: Fl.Val, +z: Fl.Val) -> Does(bs => d => fs => Wa.St(d, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(v, x), y), z), fs), v, 3n):
  (Do.on{Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(v, x), y), z)}, (Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(v, x), y), z)), 1n+Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(v, x), y)), 3n+Fl.Val.length(v),
    Vs.length.snoc(Fl.Val.snoc(Fl.Val.snoc(v, x), y), z), Equal.cong(Nat, Nat, i => 1n+i, Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(v, x), y)), 2n+Fl.Val.length(v), two.length(v, x, y))), +bs => +d => +fs => +cs => +r => +gs => ({==}, {==})))

def with(m: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Code -> Ac.Fs() -> Fl.Step, +v: Fl.Val, +n: Nat, h: @+x: Fl.Val -> Does(bs => d => fs => k(x)(d)(fs), v, n)) -> Does(bs => d => fs => Fl.Step.with(m, x => k(x)(d)(fs)), v, n):
  match m:
    case Some{+x}:
      h(x)
    case None{}:
      wrong(v, n)

def gate(b: Bool, -i: Fl.Code -> Fl.Code, +v: Fl.Val, +n: Nat, h: Does(bs => d => fs => Fl.State.step.of(bs, Fl.State{i(d), v, fs}), v, n)) -> Does(bs => d => fs => Fl.State.step.if(b, bs, Fl.State{i(d), v, fs}), v, n):
  match b:
    case True{}:
      h
    case False{}:
      wrong(v, n)

def Instr(-i: Fl.Code -> Fl.Code, +v: Fl.Val, +n: Nat) -> Type:
  Does(bs => d => fs => Fl.State.step(bs, Fl.State{i(d), v, fs}), v, n)

def if.does(b: Bool, -w: Fl.Val, +v: Fl.Val, +n: Nat, h: Does(bs => d => fs => Wa.St(d, w, fs), v, n)) -> Does(bs => d => fs => Fl.Step.if(b, Fl.State{d, w, fs}), v, n):
  match b:
    case True{}:
      h
    case False{}:
      stuck(v, n)

def split.does(t: Maybe<&2, Fl.Two>, +q: Bool, +v: Fl.Val) -> Does(bs => d => fs => Fl.Step.split(q, t, d, v, fs), v, 2n):
  match t:
    case Some{Fl.Two{+r, +x, +y}}:
      if.does(Nt.Bool.is_eq(q, Cd.Quan.is_dead(r)), Fl.Val.snoc(Fl.Val.snoc(v, x), y), v, 2n, two(v, x, y))
    case None{}:
      stuck(v, 2n)

def unpair.does(t: Maybe<&2, Fl.Two>, +v: Fl.Val) -> Does(bs => d => fs => Fl.Step.unpair(t, d, v, fs), v, 3n):
  match t:
    case Some{Fl.Two{+r, +x, +y}}:
      three(v, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(r))}, x, y)
    case None{}:
      stuck(v, 3n)

def bind.does(m: Maybe<&2, Fl.Val>, +v: Fl.Val) -> Does(bs => d => fs => Fl.Step.bind(m, d, v, fs), v, 1n):
  match m:
    case Some{+x}:
      one(v, x)
    case None{}:
      stuck(v, 1n)

def open.does(x: Fl.Val, +v: Fl.Val) -> Does(bs => d => fs => Fl.Step.open(x, d, v, fs), v, 2n):
  match x:
    case Fl.Val.con{+a, +b}:
      two(v, a, b)
    case Fl.Val.lab{_}:
      wrong(v, 2n)
    case Fl.Val.rfl{}:
      wrong(v, 2n)
    case Fl.Val.opq{}:
      wrong(v, 2n)
    case Fl.Val.tup{_, _, _}:
      wrong(v, 2n)
    case Fl.Val.ctor{_, _}:
      wrong(v, 2n)
    case Fl.Val.nat{_}:
      wrong(v, 2n)
    case Fl.Val.u32{_}:
      wrong(v, 2n)
    case Fl.Val.word{_, _}:
      wrong(v, 2n)
    case Fl.Val.odd{_}:
      wrong(v, 2n)
    case Fl.Val.fun{_, _}:
      wrong(v, 2n)
    case Fl.Val.exp{_, _}:
      wrong(v, 2n)
    case Fl.Val.nil{}:
      wrong(v, 2n)

def rfl.does(x: Fl.Val, +v: Fl.Val) -> Does(bs => d => fs => Fl.Step.rfl(x, Fl.State{d, v, fs}), v, 0n):
  match x:
    case Fl.Val.rfl{}:
      stay(v)
    case Fl.Val.lab{_}:
      stuck(v, 0n)
    case Fl.Val.opq{}:
      stuck(v, 0n)
    case Fl.Val.tup{_, _, _}:
      stuck(v, 0n)
    case Fl.Val.ctor{_, _}:
      stuck(v, 0n)
    case Fl.Val.nat{_}:
      stuck(v, 0n)
    case Fl.Val.u32{_}:
      stuck(v, 0n)
    case Fl.Val.word{_, _}:
      stuck(v, 0n)
    case Fl.Val.odd{_}:
      stuck(v, 0n)
    case Fl.Val.fun{_, _}:
      stuck(v, 0n)
    case Fl.Val.exp{_, _}:
      stuck(v, 0n)
    case Fl.Val.nil{}:
      stuck(v, 0n)
    case Fl.Val.con{_, _}:
      stuck(v, 0n)

def op.instr(+o: Fl.Op, +v: Fl.Val) -> Instr(d => Fl.Code.op{o, d}, v, 1n):
  gate(Fl.Op.is_fine(o, v), d => Fl.Code.op{o, d}, v, 1n, with(Fl.Op.run(o, v), x => d => fs => Wa.St(d, Fl.Val.snoc(v, x), fs), v, 1n, +x => one(v, x)))

def open.instr(+a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.open{a, d}, v, 2n):
  with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.open(x, d, v, fs), v, 2n, +x => open.does(x, v))

def split.instr(+q: Bool, +a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.split{q, a, d}, v, 2n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.split{q, a, d}, v, 2n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.split(q, Fl.Val.two(x), d, v, fs), v, 2n, +x => split.does(Fl.Val.two(x), q, v)))

def pair.instr(+q: Bool, +a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.pair{q, a, d}, v, 2n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.pair{q, a, d}, v, 2n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.split(q, Fl.Val.pair(x), d, v, fs), v, 2n, +x => split.does(Fl.Val.pair(x), q, v)))

def unpair.instr(+a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.unpair{a, d}, v, 3n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.unpair{a, d}, v, 3n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.unpair(Fl.Val.two(x), d, v, fs), v, 3n, +x => unpair.does(Fl.Val.two(x), v)))

def data.instr(+a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.data{a, d}, v, 0n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.data{a, d}, v, 0n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.if(Fl.Val.is_data(x), Fl.State{d, v, fs}), v, 0n, +x => if.does(Fl.Val.is_data(x), v, v, 0n, stay(v))))

def rfl.instr(+a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.rfl{a, d}, v, 0n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.rfl{a, d}, v, 0n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.rfl(x, Fl.State{d, v, fs}), v, 0n, +x => rfl.does(x, v)))

def norm.instr(+a: Fl.Atom, +v: Fl.Val) -> Instr(d => Fl.Code.norm{a, d}, v, 1n):
  gate(Fl.Atom.is_term(v, a), d => Fl.Code.norm{a, d}, v, 1n, with(Fl.Atom.val(v, a), x => d => fs => Fl.Step.bind(Fl.Val.norm(x), d, v, fs), v, 1n, +x => bind.does(Fl.Val.norm(x), v)))

# Where the cut code comes to
# ---------------------------

def Beside.js(b: Nc.Beside) -> Ac.Fs():
  match b:
    case Nc.Beside{_, _, _, _, _, js}:
      js

# a helper comes to the start of b, a main to the call of the hook over the frame of b
def Stop(e: Cu.End, b: Nc.Beside, fs: Ac.Fs()) -> Fl.Step:
  match e b:
    case Cu.End.value{} Nc.Beside{_, v, _, g, _, _}:
      Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{g, fs})
    case Cu.End.call{} Nc.Beside{c, v, _, _, _, _}:
      Wa.St(c, v, fs)

def Found(+cs: Bs(), +c: Fl.Code, +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs()) -> Data:
  K.P2({Beside.js(b) == js : Ac.Fs()}, A.Ex(Nat, n => {Fl.State.run(n, cs, Wa.St(c, v, fs)) == Stop(e, b, fs) : Fl.Step}))

def run.up(-bs: Bs(), -s: Fl.State, -t: Fl.Step, -z: Fl.Step, e: {Fl.State.step(bs, s) == t : Fl.Step}, h: A.Ex(Nat, n => {Fl.State.run(n, bs, t) == z : Fl.Step})) -> A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == z : Fl.Step}):
  (+n, q) = h
  (1n+n, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), t, e) : {Fl.State.run(n, bs, _) == z : Fl.Step}; q))

def found.up(-cs: Bs(), -c: Fl.Code, -v: Fl.Val, -c2: Fl.Code, -w: Fl.Val, -e: Cu.End, -b: Nc.Beside, -js: Ac.Fs(), -fs: Ac.Fs(), q: {Fl.State.step(cs, Fl.State{c, v, fs}) == Wa.St(c2, w, fs) : Fl.Step}, f: Found(cs, c2, w, e, b, js, fs)) ->
  Found(cs, c, v, e, b, js, fs):
  (x, y) = f
  (x, run.up(cs, Fl.State{c, v, fs}, Wa.St(c2, w, fs), Stop(e, b, fs), q, y))

# after m more steps
def Later(+m: Nat, +bs: Bs(), +cs: Bs(), +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs()) -> Type:
  @+c: Fl.Code -> @+h0: Nc.Holes() -> @+hs: Nc.Holes() -> @+v: Fl.Val -> @+r: Fl.Code -> Q.In(h0, hs) -> {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{r} : Maybe<&2, Fl.Code>} ->
    {Nc.Beside.find(m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()} -> Found(cs, r, v, e, b, js, fs)

def do.found(o: Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(),
  l: Do.long(o, v, n), f: {Fl.State.step(cs, Fl.State{i(r), v, fs}) == Do.step(o, r, fs) : Fl.Step}, u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, Do.step(o, d, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, i(r), v, e, b, js, fs):
  match o:
    case Do.on{+w}:
      found.up(cs, i(r), v, r, w, e, b, js, fs, f, ih(d, h0, hs, w, r, u, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : {Cu.Code.cut(d, _, h0, e) == Some{r} : Maybe<&2, Fl.Code>}; c), g))
    case Do.stuck{}:
      Wa.not.found(Found(cs, i(r), v, e, b, js, fs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), b, {==}, Wa.find.stuck(m, bs, hs), g)
    case Do.wrong{}:
      Wa.not.found(Found(cs, i(r), v, e, b, js, fs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(m, bs, hs), g)

def step.to(-bs: Bs(), -s: Fl.Step, -t: Fl.Step, -m: Nat, -hs: Nc.Holes(), -b: Nc.Beside, e: {s == t : Fl.Step}, g: {Nc.Beside.find(m, bs, s, hs) == Some{b} : Wa.MB()}) -> {Nc.Beside.find(m, bs, t, hs) == Some{b} : Wa.MB()}:
  %e : {Nc.Beside.find(m, bs, _, hs) == Some{b} : Wa.MB()}
  g

def instr.go(+o: Do, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(),
  l: Do.long(o, v, n), +f: K.P2({Fl.State.step(bs, Fl.State{i(d), v, js}) == Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == Do.step(o, r, fs) : Fl.Step}), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, i(r), v, e, b, js, fs):
  do.found(o, i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, l, K.p2.snd({Fl.State.step(bs, Fl.State{i(d), v, js}) == Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == Do.step(o, r, fs) : Fl.Step}, f), u, c,
    step.to(bs, Fl.State.step(bs, Fl.State{i(d), v, js}), Do.step(o, d, js), m, hs, b, K.p2.fst({Fl.State.step(bs, Fl.State{i(d), v, js}) == Do.step(o, d, js) : Fl.Step}, {Fl.State.step(cs, Fl.State{i(r), v, fs}) == Do.step(o, r, fs) : Fl.Step}, f), g), ih)

def instr.found(-i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +r: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == Some{r} : Maybe<&2, Fl.Code>}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, i(r), v, e, b, js, fs):
  (+o, p) = x
  (l, f) = p
  instr.go(o, i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, l, f(bs, d, js, cs, r, fs), u, c, g, ih)

# The code after it
# -----------------

def MC() -> Data:
  Maybe<&2, Fl.Code>

# the cut z of the next code gives the cut c2 of the whole
def map.found(z: MC(), -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: Instr(i, v, n), u: Q.In(h0, hs),
  q: {Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e) == z : MC()}, c: {Maybe.map(&2, Fl.Code, Fl.Code, i, z) == Some{c2} : MC()}, g: {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), hs) == Some{b} : Wa.MB()},
  ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match z:
    case Some{+r}:
      %Equal.sym(Fl.Code, c2, i(r), K.some.inj(Fl.Code, c2, i(r), Equal.sym(MC(), Some{i(r)}, Some{c2}, c))) : Found(cs, _, v, e, b, js, fs)
      instr.found(i, n, m, bs, cs, d, r, h0, hs, v, e, b, js, fs, x, u, q, g, ih)
    case None{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)

# an instruction that uses a value. t0, t: it is there with the holes h0, and with hs
def use.found(t0: Bool, t: Bool, -i: Fl.Code -> Fl.Code, +n: Nat, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), x: Instr(i, v, n), u: Q.In(h0, hs),
  c: {Cu.Code.bind(Nc.Holes.when(t0, h0), h => Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h, e), i) == Some{c2} : MC()},
  g: {Nc.Beside.or(None{}, Nc.Holes.when(t, hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match t0 t:
    case True{} True{}:
      map.found(Cu.Code.cut(d, Nat.add(n, Fl.Val.length(v)), h0, e), i, n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, x, u, {==}, c, g, ih)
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
def op.found(t0: Bool, t: Bool, z: Bool, +o: Fl.Op, +m: Nat, +bs: Bs(), +cs: Bs(), +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), w: A.T(t) -> A.T(t0),
  c: {Cu.Code.bind(Nc.Op.holes.if(t0, z, Fl.Val.length(v), h0), h => Cu.Code.cut(d, 1n+Fl.Val.length(v), h, e), r => Fl.Code.op{o, r}) == Some{c2} : MC()},
  g: {Nc.Beside.or(None{}, Nc.Op.holes.if(t, z, Fl.Val.length(v), hs), h => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, v, js}), h)) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match t0 t z:
    case True{} True{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, op.instr(o, v), u, {==}, c, g, ih)
    case True{} True{} False{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, op.instr(o, v), u, {==}, c, g, ih)
    case True{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), h0, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, h0, Con{Fl.Val.length(v), hs}, v, e, b, js, fs, op.instr(o, v), Q.in.wide(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih)
    case True{} False{} False{}:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, g)
    case False{} True{} True{}:
      K.ff(Found(cs, c2, v, e, b, js, fs), w({==}))
    case False{} True{} False{}:
      K.none.some(Fl.Code, Found(cs, c2, v, e, b, js, fs), c2, c)
    case False{} False{} True{}:
      map.found(Cu.Code.cut(d, 1n+Fl.Val.length(v), Con{Fl.Val.length(v), h0}, e), r => Fl.Code.op{o, r}, 1n, m, bs, cs, d, c2, Con{Fl.Val.length(v), h0}, Con{Fl.Val.length(v), hs}, v, e, b, js, fs, op.instr(o, v), in.both(h0, hs, Fl.Val.length(v), u), {==}, c, g, ih)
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

def here.found(e: Cu.End, +cs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +ws: Fl.Val, +js: Ac.Fs(), +fs: Ac.Fs(), q: {Fl.Atom.vals(v, as) == Some{ws} : A.MV()}) ->
  Found(cs, Cu.End.code(e, g, as, d), v, e, Nc.Beside{d, v, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, js, fs):
  match e:
    case Cu.End.value{}:
      ({==}, (1n, (%Equal.sym(A.MV(), Fl.Atom.vals(v, as), Some{ws}, q) :
        {Fl.Step.with(_, us => Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{Fl.Frame{g, us}, fs})) ==
          Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{Fl.Frame{g, ws}, fs}) : Fl.Step}; {==})))
    case Cu.End.call{}:
      ({==}, (0n, {==}))

def push.found(ok: Bool, vs: A.MV(), +m: Nat, +bs: Bs(), +cs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs),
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

def last.found(z: Bool, +m: Nat, +bs: Bs(), +cs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +c2: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs),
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

def code.found(c: Fl.Code, +m: Nat, +bs: Bs(), +cs: Bs(), +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}, ih: Later(m, bs, cs, e, b, js, fs)) -> Found(cs, c2, v, e, b, js, fs):
  match c:
    case Fl.Code.op{+o, +d}:
      op.found(Nc.Op.is_there(o, h0), Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, u, +t => Cv.op.cover(o, hs, hs, h0, u, t, t), q, h, ih)
    case Fl.Code.push{+g, +as, +d}:
      last.found(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})), m, bs, cs, g, as, d, c2, h0, hs, v, e, b, js, fs, u, {==}, q, h)
    case Fl.Code.open{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.open{a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, open.instr(a, v), u, q, h, ih)
    case Fl.Code.split{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.split{z, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, split.instr(z, a, v), u, q, h, ih)
    case Fl.Code.unpair{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.unpair{a, r}, 3n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, unpair.instr(a, v), u, q, h, ih)
    case Fl.Code.pair{+z, +a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.pair{z, a, r}, 2n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, pair.instr(z, a, v), u, q, h, ih)
    case Fl.Code.data{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.data{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, data.instr(a, v), u, q, h, ih)
    case Fl.Code.rfl{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.rfl{a, r}, 0n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, rfl.instr(a, v), u, q, h, ih)
    case Fl.Code.norm{+a, +d}:
      use.found(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), r => Fl.Code.norm{a, r}, 1n, m, bs, cs, d, c2, h0, hs, v, e, b, js, fs, norm.instr(a, v), u, q, h, ih)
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
def found(k: Nat, +bs: Bs(), +cs: Bs(), +c: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +js: Ac.Fs(), +fs: Ac.Fs(), +u: Q.In(h0, hs), q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{c2} : MC()},
  h: {Nc.Beside.find(k, bs, Wa.St(c, v, js), hs) == Some{b} : Wa.MB()}) -> Found(cs, c2, v, e, b, js, fs):
  match k:
    case 0n:
      K.none.some(Nc.Beside, Found(cs, c2, v, e, b, js, fs), b, h)
    case 1n+(+m):
      code.found(c, m, bs, cs, h0, hs, v, c2, e, b, js, fs, u, q, h, +d => +i0 => +ks => +w => +r => +u2 => q2 => h2 => found(m, bs, cs, d, i0, ks, w, r, e, b, js, fs, u2, q2, h2))
