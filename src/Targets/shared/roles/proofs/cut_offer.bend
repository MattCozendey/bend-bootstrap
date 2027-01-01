# What the offer of a frame with a cut is
# =======================================
#
# F: a frame whose code has a cut. The run beside takes the code of F with its values, and nothing in the place of the first one. FACT place: this run
# gets stuck or wrong before the push at the cut, or the offer of F is there, and it has the values that the mask of the cut lets go over, and the other
# levels for holes. The first case is there: see offer_unreal.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Native/proofs/scan.bend as Sc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_quiet.bend as Q
import ./mask_bits.bend as Mb
import ./more_run.bend as M

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MC() -> Data:
  Maybe<&2, Fl.Code>

def MH() -> Data:
  Maybe<&2, Nc.Holes()>

def is.cut(+c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +e: Cu.End) -> Bool:
  Maybe.is_some(&2, Fl.Code, Cu.Code.cut(c, n, hs, e))

def is.found(+k: Nat, +bs: M.Bs(), +s: Fl.Step, +hs: Nc.Holes()) -> Bool:
  Maybe.is_some(&2, Nc.Beside, Nc.Beside.find(k, bs, s, hs))

# the run ends with no value
def Step.fails(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

def Fails(+bs: M.Bs(), +s: Fl.Step) -> Data:
  A.Ex(Nat, n => T(Step.fails(Fl.State.run(n, bs, s))))

# how many instructions come before the push
def depth(c: Fl.Code) -> Nat:
  match c:
    case Fl.Code.op{_, d}:
      1n+depth(d)
    case Fl.Code.open{_, d}:
      1n+depth(d)
    case Fl.Code.split{_, _, d}:
      1n+depth(d)
    case Fl.Code.unpair{_, d}:
      1n+depth(d)
    case Fl.Code.pair{_, _, d}:
      1n+depth(d)
    case Fl.Code.data{_, d}:
      1n+depth(d)
    case Fl.Code.rfl{_, d}:
      1n+depth(d)
    case Fl.Code.norm{_, d}:
      1n+depth(d)
    case _:
      0n

# s is before a push whose values are there
def Step.pushes(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{_, as, _}, v, _}}:
      Maybe.is_some(&2, Fl.Val, Fl.Atom.vals(v, as))
    case _:
      False{}

# the run gets to the push
def Comes(+bs: M.Bs(), +c: Fl.Code, +v: Fl.Val, +js: Ac.Fs()) -> Data:
  T(Step.pushes(Fl.State.run(depth(c), bs, Wa.St(c, v, js))))

# after its instructions and no fewer the run beside with the holes hs finds a B, just when the code has a cut with them
def Seen(+k: Nat, +bs: M.Bs(), +c: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +js: Ac.Fs(), +e: Cu.End) -> Data:
  K.P2({Nc.Beside.find(k, bs, Wa.St(c, v, js), hs) == None{} : Wa.MB()}, {is.found(1n+k, bs, Wa.St(c, v, js), hs) == is.cut(c, Fl.Val.length(v), hs, e) : Bool})

# The push
# --------

def last.beside(s: Nc.Reads, z: Q.Z(s)) -> {Nc.Reads.is_beside(s) == Cu.Reads.is_last(s) : Bool}:
  match s:
    case Nc.Reads{+t, +c, Con{+x, +ws}}:
      Q.con.nil({Nc.Reads.is_beside(Nc.Reads{t, c, Con{x, ws}}) == Cu.Reads.is_last(Nc.Reads{t, c, Con{x, ws}}) : Bool}, x, ws, z)
    case Nc.Reads{True{}, True{}, Nil{}}:
      {==}
    case Nc.Reads{True{}, False{}, Nil{}}:
      {==}
    case Nc.Reads{False{}, True{}, Nil{}}:
      {==}
    case Nc.Reads{False{}, False{}, Nil{}}:
      {==}

def when.some(t: Bool, +c: Fl.Code) -> {Maybe.is_some(&2, Fl.Code, Cu.Code.when(t, c)) == t : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def when.yes(t: Bool, +c: Fl.Code, +r: Fl.Code, q: {Cu.Code.when(t, c) == Some{r} : MC()}) -> T(t):
  match t:
    case True{}:
      {==}
    case False{}:
      K.none.some(Fl.Code, T(False{}), r, q)

def Here(+t: Bool, +vs: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +v: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> Wa.MB():
  Nc.Beside.or(Nc.Beside.with(t, vs, g, as, d, v, hs, js), Some{hs}, h => None{})

def here.some(t: Bool, +ws: Fl.Val, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +v: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> {Maybe.is_some(&2, Nc.Beside, Here(t, Some{ws}, g, as, d, v, hs, js)) == t : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def push.seen(vs: A.MV(), +bs: M.Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: Q.In(h0, hs), +v: Fl.Val, +js: Ac.Fs(), +e: Cu.End, +q: {Fl.Atom.vals(v, as) == vs : A.MV()}, +c: T(Maybe.is_some(&2, Fl.Val, vs)),
  +l: T(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})))) -> Seen(0n, bs, Fl.Code.push{g, as, d}, hs, v, js, e):
  match vs:
    case None{}:
      K.ff(Seen(0n, bs, Fl.Code.push{g, as, d}, hs, v, js, e), c)
    case Some{+ws}:
      +s = Nc.Code.scan(d, Fl.Val.length(v), hs, Nil{})
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Nc.Beside, Here(Nc.Reads.is_beside(s), Fl.Atom.vals(v, as), g, as, d, v, hs, js)), Nc.Reads.is_beside(s), Maybe.is_some(&2, Fl.Code, Cu.Code.when(Cu.Reads.is_last(s), Cu.End.code(e, g, as, d))),
        (%Equal.sym(A.MV(), Fl.Atom.vals(v, as), Some{ws}, q) : {Maybe.is_some(&2, Nc.Beside, Here(Nc.Reads.is_beside(s), _, g, as, d, v, hs, js)) == Nc.Reads.is_beside(s) : Bool}; here.some(Nc.Reads.is_beside(s), ws, g, as, d, v, hs, js)),
        Equal.trans(Bool, Nc.Reads.is_beside(s), Cu.Reads.is_last(s), Maybe.is_some(&2, Fl.Code, Cu.Code.when(Cu.Reads.is_last(s), Cu.End.code(e, g, as, d))),
          last.beside(s, Q.quiet(d, h0, hs, u, Fl.Val.length(v), F.last.quiet(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{}), l))),
          Equal.sym(Bool, Maybe.is_some(&2, Fl.Code, Cu.Code.when(Cu.Reads.is_last(s), Cu.End.code(e, g, as, d))), Cu.Reads.is_last(s), when.some(Cu.Reads.is_last(s), Cu.End.code(e, g, as, d))))))

# the run comes to the push, or it fails
def Way(+bs: M.Bs(), +c: Fl.Code, +v: Fl.Val, +js: Ac.Fs()) -> Data:
  Either<&2, &2, Fails(bs, Wa.St(c, v, js)), Comes(bs, c, v, js)>

def push.way(vs: A.MV(), +bs: M.Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +v: Fl.Val, +js: Ac.Fs(), +q: {Fl.Atom.vals(v, as) == vs : A.MV()}) -> Way(bs, Fl.Code.push{g, as, d}, v, js):
  match vs:
    case Some{+ws}:
      Inr{(%Equal.sym(A.MV(), Fl.Atom.vals(v, as), Some{ws}, q) : T(Maybe.is_some(&2, Fl.Val, _)); {==})}
    case None{}:
      Inl{(1n, (%Equal.sym(A.MV(), Fl.Atom.vals(v, as), None{}, q) : T(Step.fails(Fl.Step.with(_, us => Fl.Step.next{Fl.State{d, v, Con{Fl.Frame{g, us}, js}}}))); {==}))}

# One instruction before
# ----------------------

def run.stuck(n: Nat, +bs: M.Bs()) -> {Fl.State.run(n, bs, Fl.Step.stuck{}) == Fl.Step.stuck{} : Fl.Step}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the holes z after the instruction, and the cut of the code after it
def Next(+z: MH(), +d: Fl.Code, +n: Nat, +e: Cu.End) -> Data:
  A.Ex(Nc.Holes(), h => K.P2({z == Some{h} : MH()}, A.Ex(Fl.Code, r => {Cu.Code.cut(d, n, h, e) == Some{r} : MC()})))

def next.map(z: MC(), -i: Fl.Code -> Fl.Code, +r: Fl.Code, q: {Maybe.map(&2, Fl.Code, Fl.Code, i, z) == Some{r} : MC()}) -> A.Ex(Fl.Code, x => {z == Some{x} : MC()}):
  match z:
    case Some{+x}:
      (x, {==})
    case None{}:
      K.none.some(Fl.Code, A.Ex(Fl.Code, x => {None{} == Some{x} : MC()}), r, q)

def next.of(z: MH(), -i: Fl.Code -> Fl.Code, +d: Fl.Code, +n: Nat, +e: Cu.End, +r: Fl.Code, q: {Cu.Code.bind(z, h => Cu.Code.cut(d, n, h, e), i) == Some{r} : MC()}) -> Next(z, d, n, e):
  match z:
    case Some{+h}:
      (h, ({==}, next.map(Cu.Code.cut(d, n, h, e), i, r, q)))
    case None{}:
      K.none.some(Fl.Code, Next(None{}, d, n, e), r, q)

def next.use(-z: MH(), -d: Fl.Code, -n: Nat, -e: Cu.End, -G: Type, x: Next(z, d, n, e), k: @+h: Nc.Holes() -> @+a: {z == Some{h} : MH()} -> @+r: Fl.Code -> @+b: {Cu.Code.cut(d, n, h, e) == Some{r} : MC()} -> G) -> G:
  (+h, (+a, (+r, +b))) = x
  k(h)(a)(r)(b)

def fails.up(+bs: M.Bs(), -s: Fl.State, h: Fails(bs, Fl.State.step(bs, s))) -> Fails(bs, Fl.Step.next{s}):
  (+n, q) = h
  (1n+n, q)

def step.on(+bs: M.Bs(), -s: Fl.State, +d: Fl.Code, +w: Fl.Val, +js: Ac.Fs(), +f: {Fl.State.step(bs, s) == Wa.St(d, w, js) : Fl.Step}, h: Way(bs, d, w, js)) ->
  Either<&2, &2, Fails(bs, Fl.Step.next{s}), T(Step.pushes(Fl.State.run(1n+depth(d), bs, Fl.Step.next{s})))>:
  match h:
    case Inl{a}:
      Inl{fails.up(bs, s, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), Wa.St(d, w, js), f) : Fails(bs, _); a))}
    case Inr{b}:
      Inr{(%Equal.sym(Fl.Step, Fl.State.step(bs, s), Wa.St(d, w, js), f) : T(Step.pushes(Fl.State.run(depth(d), bs, _))); b)}

def step.way(o: F.Do, +bs: M.Bs(), -s: Fl.State, +d: Fl.Code, +v: Fl.Val, +n: Nat, +js: Ac.Fs(), +l: F.Do.long(o, v, n), +f: {Fl.State.step(bs, s) == F.Do.step(o, d, js) : Fl.Step}, ih: @+w: Fl.Val -> {Fl.Val.length(w) == Nat.add(n, Fl.Val.length(v)) : Nat} -> Way(bs, d, w, js)) ->
  Either<&2, &2, Fails(bs, Fl.Step.next{s}), T(Step.pushes(Fl.State.run(1n+depth(d), bs, Fl.Step.next{s})))>:
  match o:
    case F.Do.on{+w}:
      step.on(bs, s, d, w, js, f, ih(w)(l))
    case F.Do.stuck{}:
      Inl{(1n, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), Fl.Step.stuck{}, f) : T(Step.fails(_)); {==}))}
    case F.Do.wrong{}:
      Inl{(1n, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), Fl.Step.wrong{}, f) : T(Step.fails(_)); {==}))}

def instr.way(-i: Fl.Code -> Fl.Code, +bs: M.Bs(), +d: Fl.Code, +v: Fl.Val, +n: Nat, +js: Ac.Fs(), x: F.Instr(i, v, n), ih: @+w: Fl.Val -> {Fl.Val.length(w) == Nat.add(n, Fl.Val.length(v)) : Nat} -> Way(bs, d, w, js)) ->
  Either<&2, &2, Fails(bs, Wa.St(i(d), v, js)), T(Step.pushes(Fl.State.run(1n+depth(d), bs, Wa.St(i(d), v, js))))>:
  (+o, (l, f)) = x
  +b = f(bs, d, js, bs, d, js)
  step.way(o, bs, Fl.State{i(d), v, js}, d, v, n, js, l, K.p2.fst({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, b), ih)

# FACT: a code with a cut comes to its push, or fails before
def way(c: Fl.Code, +bs: M.Bs(), +h0: Nc.Holes(), +v: Fl.Val, +js: Ac.Fs(), +n: Nat, +e: Cu.End, +r: Fl.Code, +q: {Cu.Code.cut(c, n, h0, e) == Some{r} : MC()}) -> Way(bs, c, v, js):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      push.way(Fl.Atom.vals(v, as), bs, g, as, d, v, js, {==})
    case Fl.Code.op{+o, +d}:
      next.use(Nc.Op.holes(o, n, h0), d, 1n+n, e, Way(bs, Fl.Code.op{o, d}, v, js), next.of(Nc.Op.holes(o, n, h0), x => Fl.Code.op{o, x}, d, 1n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.op{o, x}, bs, d, v, 1n, js, F.op.instr(o, v), +w => _ => way(d, bs, h1, w, js, 1n+n, e, r1, q1)))
    case Fl.Code.open{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, 2n+n, e, Way(bs, Fl.Code.open{a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.open{a, x}, d, 2n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.open{a, x}, bs, d, v, 2n, js, F.open.instr(a, v), +w => _ => way(d, bs, h1, w, js, 2n+n, e, r1, q1)))
    case Fl.Code.split{+z, +a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, 2n+n, e, Way(bs, Fl.Code.split{z, a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.split{z, a, x}, d, 2n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.split{z, a, x}, bs, d, v, 2n, js, F.split.instr(z, a, v), +w => _ => way(d, bs, h1, w, js, 2n+n, e, r1, q1)))
    case Fl.Code.unpair{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, 3n+n, e, Way(bs, Fl.Code.unpair{a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.unpair{a, x}, d, 3n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.unpair{a, x}, bs, d, v, 3n, js, F.unpair.instr(a, v), +w => _ => way(d, bs, h1, w, js, 3n+n, e, r1, q1)))
    case Fl.Code.pair{+z, +a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, 2n+n, e, Way(bs, Fl.Code.pair{z, a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.pair{z, a, x}, d, 2n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.pair{z, a, x}, bs, d, v, 2n, js, F.pair.instr(z, a, v), +w => _ => way(d, bs, h1, w, js, 2n+n, e, r1, q1)))
    case Fl.Code.data{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, n, e, Way(bs, Fl.Code.data{a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.data{a, x}, d, n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.data{a, x}, bs, d, v, 0n, js, F.data.instr(a, v), +w => _ => way(d, bs, h1, w, js, n, e, r1, q1)))
    case Fl.Code.rfl{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, n, e, Way(bs, Fl.Code.rfl{a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.rfl{a, x}, d, n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.rfl{a, x}, bs, d, v, 0n, js, F.rfl.instr(a, v), +w => _ => way(d, bs, h1, w, js, n, e, r1, q1)))
    case Fl.Code.norm{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, 1n+n, e, Way(bs, Fl.Code.norm{a, d}, v, js), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.norm{a, x}, d, 1n+n, e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.way(x => Fl.Code.norm{a, x}, bs, d, v, 1n, js, F.norm.instr(a, v), +w => _ => way(d, bs, h1, w, js, 1n+n, e, r1, q1)))
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.mat{x0, x1, x2, x3}, v, js), r, q)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, v, js), r, q)
    case Fl.Code.more{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.more{x0, x1, x2}, v, js), r, q)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.num{x0, x1, x2, x3}, v, js), r, q)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.test{x0, x1, x2, x3, x4}, v, js), r, q)
    case Fl.Code.len{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.len{x0, x1, x2}, v, js), r, q)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.at{x0, x1, x2, x3, x4}, v, js), r, q)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, v, js), r, q)
    case Fl.Code.ret{+x0}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.ret{x0}, v, js), r, q)
    case Fl.Code.eval{+x0}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.eval{x0}, v, js), r, q)
    case Fl.Code.app{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.app{x0, x1, x2}, v, js), r, q)
    case Fl.Code.apply{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.apply{x0, x1, x2}, v, js), r, q)
    case Fl.Code.jump{+x0, +x1}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.jump{x0, x1}, v, js), r, q)
    case Fl.Code.min{+x0, +x1}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.min{x0, x1}, v, js), r, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Way(bs, Fl.Code.stuck{}, v, js), r, q)

# What the run beside finds
# -------------------------

def map.some(z: MC(), -i: Fl.Code -> Fl.Code) -> {Maybe.is_some(&2, Fl.Code, z) == Maybe.is_some(&2, Fl.Code, Maybe.map(&2, Fl.Code, Fl.Code, i, z)) : Bool}:
  match z:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the holes z are those after the instruction. t: the step after it
def Asked(-i: Fl.Code -> Fl.Code, +k: Nat, +bs: M.Bs(), +t: Fl.Step, z: MH(), +d: Fl.Code, +n: Nat, +e: Cu.End) -> Data:
  K.P2({Nc.Beside.or(None{}, z, h => Nc.Beside.find(k, bs, t, h)) == None{} : Wa.MB()},
    {Maybe.is_some(&2, Nc.Beside, Nc.Beside.or(None{}, z, h => Nc.Beside.find(1n+k, bs, t, h))) == Maybe.is_some(&2, Fl.Code, Cu.Code.bind(z, h => Cu.Code.cut(d, n, h, e), i)) : Bool})

def asked.some(-i: Fl.Code -> Fl.Code, +k: Nat, +bs: M.Bs(), +d: Fl.Code, +w: Fl.Val, +js: Ac.Fs(), +h: Nc.Holes(), +e: Cu.End, s: Seen(k, bs, d, h, w, js, e)) -> Asked(i, k, bs, Wa.St(d, w, js), Some{h}, d, Fl.Val.length(w), e):
  (a, b) = s
  (a, Equal.trans(Bool, is.found(1n+k, bs, Wa.St(d, w, js), h), is.cut(d, Fl.Val.length(w), h, e), Maybe.is_some(&2, Fl.Code, Maybe.map(&2, Fl.Code, Fl.Code, i, Cu.Code.cut(d, Fl.Val.length(w), h, e))), b, map.some(Cu.Code.cut(d, Fl.Val.length(w), h, e), i)))

def asked(z: MH(), -i: Fl.Code -> Fl.Code, +k: Nat, +bs: M.Bs(), +d: Fl.Code, +w: Fl.Val, +js: Ac.Fs(), +e: Cu.End, ih: @+h: Nc.Holes() -> {z == Some{h} : MH()} -> Seen(k, bs, d, h, w, js, e)) -> Asked(i, k, bs, Wa.St(d, w, js), z, d, Fl.Val.length(w), e):
  match z:
    case Some{+h}:
      asked.some(i, k, bs, d, w, js, h, e, ih(h)({==}))
    case None{}:
      ({==}, {==})

def do.seen(o: F.Do, -i: Fl.Code -> Fl.Code, +bs: M.Bs(), -t: Fl.Step, +d: Fl.Code, +v: Fl.Val, +n: Nat, +js: Ac.Fs(), +z: MH(), +e: Cu.End, +l: F.Do.long(o, v, n), +f: {t == F.Do.step(o, d, js) : Fl.Step}, +c: T(Step.pushes(Fl.State.run(depth(d), bs, t))),
  ih: @+w: Fl.Val -> {Fl.Val.length(w) == Nat.add(n, Fl.Val.length(v)) : Nat} -> Comes(bs, d, w, js) -> @+h: Nc.Holes() -> {z == Some{h} : MH()} -> Seen(depth(d), bs, d, h, w, js, e)) -> Asked(i, depth(d), bs, t, z, d, Nat.add(n, Fl.Val.length(v)), e):
  match o:
    case F.Do.on{+w}:
      %Equal.sym(Fl.Step, t, Wa.St(d, w, js), f) : Asked(i, depth(d), bs, _, z, d, Nat.add(n, Fl.Val.length(v)), e)
      %l : Asked(i, depth(d), bs, Wa.St(d, w, js), z, d, _, e)
      asked(z, i, depth(d), bs, d, w, js, e, ih(w)(l)((%f : T(Step.pushes(Fl.State.run(depth(d), bs, _))); c)))
    case F.Do.stuck{}:
      K.ff(Asked(i, depth(d), bs, t, z, d, Nat.add(n, Fl.Val.length(v)), e), (%run.stuck(depth(d), bs) : T(Step.pushes(_)); (%f : T(Step.pushes(Fl.State.run(depth(d), bs, _))); c)))
    case F.Do.wrong{}:
      K.ff(Asked(i, depth(d), bs, t, z, d, Nat.add(n, Fl.Val.length(v)), e), (%M.run.wrong(depth(d), bs) : T(Step.pushes(_)); (%f : T(Step.pushes(Fl.State.run(depth(d), bs, _))); c)))

def instr.seen(-i: Fl.Code -> Fl.Code, +bs: M.Bs(), +d: Fl.Code, +v: Fl.Val, +n: Nat, +js: Ac.Fs(), +z: MH(), +e: Cu.End, x: F.Instr(i, v, n), +c: T(Step.pushes(Fl.State.run(1n+depth(d), bs, Wa.St(i(d), v, js)))),
  ih: @+w: Fl.Val -> {Fl.Val.length(w) == Nat.add(n, Fl.Val.length(v)) : Nat} -> Comes(bs, d, w, js) -> @+h: Nc.Holes() -> {z == Some{h} : MH()} -> Seen(depth(d), bs, d, h, w, js, e)) -> Asked(i, depth(d), bs, Fl.State.step(bs, Fl.State{i(d), v, js}), z, d, Nat.add(n, Fl.Val.length(v)), e):
  (+o, (l, f)) = x
  +b = f(bs, d, js, bs, d, js)
  do.seen(o, i, bs, Fl.State.step(bs, Fl.State{i(d), v, js}), d, v, n, js, z, e, l, K.p2.fst({Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(bs, Fl.State{i(d), v, js}) == F.Do.step(o, d, js) : Fl.Step}, b), c, ih)

# more holes before an instruction are more after it
def use.grow(t0: Bool, t: Bool, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: Q.In(h0, hs), +h1: Nc.Holes(), +h: Nc.Holes(), a: {Nc.Holes.when(t0, h0) == Some{h1} : MH()}, b: {Nc.Holes.when(t, hs) == Some{h} : MH()}) -> Q.In(h1, h):
  match t0 t:
    case True{} True{}:
      %K.some.inj(Nc.Holes(), h0, h1, a) : Q.In(_, h)
      %K.some.inj(Nc.Holes(), hs, h, b) : Q.In(h0, _)
      u
    case True{} False{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h, b)
    case False{} True{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h1, a)
    case False{} False{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h1, a)

def op.grow(t0: Bool, t: Bool, z: Bool, +n: Nat, +h0: Nc.Holes(), +hs: Nc.Holes(), +u: Q.In(h0, hs), +h1: Nc.Holes(), +h: Nc.Holes(), w: T(t) -> T(t0), a: {Nc.Op.holes.if(t0, z, n, h0) == Some{h1} : MH()}, b: {Nc.Op.holes.if(t, z, n, hs) == Some{h} : MH()}) -> Q.In(h1, h):
  match t0 t z:
    case True{} True{} True{}:
      %K.some.inj(Nc.Holes(), h0, h1, a) : Q.In(_, h)
      %K.some.inj(Nc.Holes(), hs, h, b) : Q.In(h0, _)
      u
    case True{} True{} False{}:
      %K.some.inj(Nc.Holes(), h0, h1, a) : Q.In(_, h)
      %K.some.inj(Nc.Holes(), hs, h, b) : Q.In(h0, _)
      u
    case True{} False{} True{}:
      %K.some.inj(Nc.Holes(), h0, h1, a) : Q.In(_, h)
      %K.some.inj(Nc.Holes(), Con{n, hs}, h, b) : Q.In(h0, _)
      Q.in.wide(h0, hs, n, u)
    case True{} False{} False{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h, b)
    case False{} True{} True{}:
      K.ff(Q.In(h1, h), w({==}))
    case False{} True{} False{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h1, a)
    case False{} False{} True{}:
      %K.some.inj(Nc.Holes(), Con{n, h0}, h1, a) : Q.In(_, h)
      %K.some.inj(Nc.Holes(), Con{n, hs}, h, b) : Q.In(Con{n, h0}, _)
      F.in.both(h0, hs, n, u)
    case False{} False{} False{}:
      K.none.some(Nc.Holes(), Q.In(h1, h), h1, a)

# FACT: a run that comes to the push finds a B with the holes hs just when the code has a cut with them
def seen(c: Fl.Code, +bs: M.Bs(), +h0: Nc.Holes(), +hs: Nc.Holes(), +u: Q.In(h0, hs), +v: Fl.Val, +js: Ac.Fs(), +e: Cu.End, +r: Fl.Code, +q: {Cu.Code.cut(c, Fl.Val.length(v), h0, e) == Some{r} : MC()}, +y: Comes(bs, c, v, js)) -> Seen(depth(c), bs, c, hs, v, js, e):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      push.seen(Fl.Atom.vals(v, as), bs, g, as, d, h0, hs, u, v, js, e, {==}, y, when.yes(Cu.Reads.is_last(Nc.Code.scan(d, Fl.Val.length(v), h0, Nil{})), Cu.End.code(e, g, as, d), r, q))
    case Fl.Code.op{+o, +d}:
      next.use(Nc.Op.holes(o, Fl.Val.length(v), h0), d, Nat.add(1n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.op{o, d}), bs, Fl.Code.op{o, d}, hs, v, js, e), next.of(Nc.Op.holes(o, Fl.Val.length(v), h0), x => Fl.Code.op{o, x}, d, Nat.add(1n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.op{o, x}, bs, d, v, 1n, js, Nc.Op.holes(o, Fl.Val.length(v), hs), e, F.op.instr(o, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, op.grow(Nc.Op.is_there(o, h0), Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), Fl.Val.length(v), h0, hs, u, h1, h, +t => Cv.op.cover(o, hs, hs, h0, u, t, t), a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(1n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.open{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(2n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.open{a, d}), bs, Fl.Code.open{a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.open{a, x}, d, Nat.add(2n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.open{a, x}, bs, d, v, 2n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.open.instr(a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(2n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.split{+z, +a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(2n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.split{z, a, d}), bs, Fl.Code.split{z, a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.split{z, a, x}, d, Nat.add(2n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.split{z, a, x}, bs, d, v, 2n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.split.instr(z, a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(2n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.unpair{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(3n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.unpair{a, d}), bs, Fl.Code.unpair{a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.unpair{a, x}, d, Nat.add(3n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.unpair{a, x}, bs, d, v, 3n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.unpair.instr(a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(3n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.pair{+z, +a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(2n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.pair{z, a, d}), bs, Fl.Code.pair{z, a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.pair{z, a, x}, d, Nat.add(2n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.pair{z, a, x}, bs, d, v, 2n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.pair.instr(z, a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(2n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.data{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(0n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.data{a, d}), bs, Fl.Code.data{a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.data{a, x}, d, Nat.add(0n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.data{a, x}, bs, d, v, 0n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.data.instr(a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(0n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.rfl{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(0n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.rfl{a, d}), bs, Fl.Code.rfl{a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.rfl{a, x}, d, Nat.add(0n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.rfl{a, x}, bs, d, v, 0n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.rfl.instr(a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(0n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.norm{+a, +d}:
      next.use(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), d, Nat.add(1n, Fl.Val.length(v)), e, Seen(depth(Fl.Code.norm{a, d}), bs, Fl.Code.norm{a, d}, hs, v, js, e), next.of(Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), x => Fl.Code.norm{a, x}, d, Nat.add(1n, Fl.Val.length(v)), e, r, q), +h1 => +a1 => +r1 => +q1 =>
        instr.seen(x => Fl.Code.norm{a, x}, bs, d, v, 1n, js, Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), e, F.norm.instr(a, v), y, +w => +lw => +cw => +h => +b1 =>
          seen(d, bs, h1, h, use.grow(Nc.Atom.is_there(a, h0), Nc.Atom.is_there(a, hs), h0, hs, u, h1, h, a1, b1), w, js, e, r1, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(1n, Fl.Val.length(v)), lw) : {Cu.Code.cut(d, _, h1, e) == Some{r1} : MC()}; q1), cw)))
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.mat{x0, x1, x2, x3}, hs, v, js, e), r, q)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs, v, js, e), r, q)
    case Fl.Code.more{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.more{x0, x1, x2}, hs, v, js, e), r, q)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.num{x0, x1, x2, x3}, hs, v, js, e), r, q)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.test{x0, x1, x2, x3, x4}, hs, v, js, e), r, q)
    case Fl.Code.len{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.len{x0, x1, x2}, hs, v, js, e), r, q)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.at{x0, x1, x2, x3, x4}, hs, v, js, e), r, q)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs, v, js, e), r, q)
    case Fl.Code.ret{+x0}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.ret{x0}, hs, v, js, e), r, q)
    case Fl.Code.eval{+x0}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.eval{x0}, hs, v, js, e), r, q)
    case Fl.Code.app{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.app{x0, x1, x2}, hs, v, js, e), r, q)
    case Fl.Code.apply{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.apply{x0, x1, x2}, hs, v, js, e), r, q)
    case Fl.Code.jump{+x0, +x1}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.jump{x0, x1}, hs, v, js, e), r, q)
    case Fl.Code.min{+x0, +x1}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.min{x0, x1}, hs, v, js, e), r, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Seen(0n, bs, Fl.Code.stuck{}, hs, v, js, e), r, q)

# The offer
# ---------

# what main sends for the frame f with the values vs, when its cut has the mask m: the levels whose bit is there, and holes for the others
def Row.values(vs: Fl.Val, +m: U32, +i: Nat) -> Fl.Val:
  match vs:
    case Fl.Val.con{x, rest}:
      Fl.Val.con{Bool.pick(Fl.Val, Mb.Goes(m, i), x, Fl.Val.opq{}), Row.values(rest, m, 1n+i)}
    case _:
      Fl.Val.nil{}

def Row.holes(vs: Fl.Val, +m: U32, +i: Nat) -> Nc.Holes():
  match vs:
    case Fl.Val.con{_, rest}:
      Nc.Holes.add(Mb.Goes(m, i), i, Row.holes(rest, m, 1n+i))
    case _:
      Nil{}

def Row.offer(f: Nt.Fn, +vs: Fl.Val, +m: U32) -> Pa.Offer:
  Pa.Offer{f, Row.values(vs, m, 1n), Con{0n, Row.holes(vs, m, 1n)}}

def Env(+vs: Fl.Val) -> Fl.Val:
  Fl.Val.con{Fl.Val.opq{}, vs}

# the block of the frame F: its code c has a cut, and starts with the values of F
type At is Data:
  At{bs: M.Bs(), f: Nt.Fn, vs: Fl.Val, c: Fl.Code}

def At.place(x: At) -> Pa.Place:
  match x:
    case At{_, f, vs, _}:
      Pa.Place{Fl.Frame{f, vs}, [0n]}

def At.bs(x: At) -> M.Bs():
  match x:
    case At{bs, _, _, _}:
      bs

def At.mask(x: At) -> U32:
  match x:
    case At{_, _, +vs, +c}:
      Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{})

def At.long(x: At) -> Nat:
  match x:
    case At{_, _, vs, _}:
      Fl.Val.length(vs)

def At.depth(x: At) -> Nat:
  match x:
    case At{_, _, _, c}:
      depth(c)

def At.good(x: At) -> Data:
  match x:
    case At{+bs, +f, +vs, +c}:
      K.P2(K.P2({Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]) == Wa.St(c, Env(vs), Nil{}) : Fl.Step}, Comes(bs, c, Env(vs), Nil{})),
        K.P2(T(Nat.is_lt(Fl.Val.length(vs), 32n)), A.Ex(Fl.Code, r => {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{r} : MC()})))

def none.not(b: Wa.MB()) -> {Pa.Beside.is_none(b) == Bool.not(Maybe.is_some(&2, Nc.Beside, b)) : Bool}:
  match b:
    case Some{_}:
      {==}
    case None{}:
      {==}

# what the frame finds with the holes hs
def frame.seen(x: At, +g: At.good(x), +hs: Nc.Holes(), +u: Q.In([0n], hs)) -> Data:
  match x:
    case At{+bs, +f, +vs, +c}:
      K.P2({Nc.Frame.beside(depth(c), bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : Wa.MB()},
        {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(1n+depth(c), bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{})) == is.cut(c, 1n+Fl.Val.length(vs), hs, Cu.End.value{}) : Bool})

def frame.sees(x: At, +g: At.good(x), +hs: Nc.Holes(), +u: Q.In([0n], hs)) -> frame.seen(x, g, hs, u):
  match x g:
    case At{+bs, +f, +vs, +c} Tuple{Tuple{+a, +y}, Tuple{_, Tuple{+r, +q}}}:
      %Equal.sym(Fl.Step, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), Wa.St(c, Env(vs), Nil{}), a) : K.P2({Nc.Beside.find(depth(c), bs, _, hs) == None{} : Wa.MB()},
        {Maybe.is_some(&2, Nc.Beside, Nc.Beside.find(1n+depth(c), bs, _, hs)) == is.cut(c, 1n+Fl.Val.length(vs), hs, Cu.End.value{}) : Bool})
      seen(c, bs, [0n], hs, u, Env(vs), Nil{}, Cu.End.value{}, r, q, y)

# FACT: the test of the law for the level 1 + i is the bit of the mask
def needs(x: At, +g: At.good(x), +i: Nat, +l: T(Nat.is_lt(i, At.long(x)))) -> {Pa.Place.needs(At.depth(x), At.bs(x), At.place(x), 1n+i) == Mb.Goes(At.mask(x), 1n+i) : Bool}:
  match x g:
    case At{+bs, +f, +vs, +c} Tuple{+a, Tuple{+few, +q}}:
      +hs = {Con{1n+i, Con{0n, Nil{}}} : Nc.Holes()}
      +n = {1n+Fl.Val.length(vs) : Nat}
      +b = {Nc.Frame.beside(1n+depth(c), bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) : Wa.MB()}
      Equal.trans(Bool, Pa.Beside.is_none(b), Bool.not(Maybe.is_some(&2, Nc.Beside, b)), Mb.Goes(Cu.Mask.of(Fl.Val.length(vs), c, n, Cu.End.value{}), 1n+i), none.not(b),
        Equal.trans(Bool, Bool.not(Maybe.is_some(&2, Nc.Beside, b)), Bool.not(is.cut(c, n, hs, Cu.End.value{})), Mb.Goes(Cu.Mask.of(Fl.Val.length(vs), c, n, Cu.End.value{}), 1n+i),
          Equal.cong(Bool, Bool, t => Bool.not(t), Maybe.is_some(&2, Nc.Beside, b), is.cut(c, n, hs, Cu.End.value{}),
            K.p2.snd({Nc.Frame.beside(depth(c), bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : Wa.MB()}, {Maybe.is_some(&2, Nc.Beside, b) == is.cut(c, n, hs, Cu.End.value{}) : Bool}, frame.sees(At{bs, f, vs, c}, (a, (few, q)), hs, {==}))),
          Equal.sym(Bool, Mb.Goes(Cu.Mask.of(Fl.Val.length(vs), c, n, Cu.End.value{}), 1n+i), Bool.not(is.cut(c, n, hs, Cu.End.value{})), Mb.bit(Fl.Val.length(vs), c, n, Cu.End.value{}, i, l, few))))

# the level j comes before r more
def before(+j: Nat, +r: Nat, +n: Nat, e: {Nat.add(j, 1n+r) == n : Nat}) -> T(Nat.is_lt(j, n)):
  %e : T(Nat.is_lt(j, _))
  %Equal.sym(Nat, Nat.add(j, 1n+r), 1n+Nat.add(j, r), K.add.succ(j, r)) : T(Nat.is_lt(j, _))
  K.le.lt(j, 1n+Nat.add(j, r), K.le.add(j, r))

def after(+j: Nat, +r: Nat, +n: Nat, e: {Nat.add(j, 1n+r) == n : Nat}) -> {Nat.add(1n+j, r) == n : Nat}:
  %K.add.succ(j, r) : {_ == n : Nat}
  e

def values.eq(ws: Fl.Val, +x: At, +g: At.good(x), +j: Nat, +e: {Nat.add(j, Fl.Val.length(ws)) == At.long(x) : Nat}) -> {Pa.Offer.values(At.depth(x), At.bs(x), At.place(x), ws, 1n+j) == Row.values(ws, At.mask(x), 1n+j) : Fl.Val}:
  match ws:
    case Fl.Val.con{+y, +rest}:
      +r = Fl.Val.length(rest)
      %Equal.sym(Bool, Pa.Place.needs(At.depth(x), At.bs(x), At.place(x), 1n+j), Mb.Goes(At.mask(x), 1n+j), needs(x, g, j, before(j, r, At.long(x), e))) :
        {Fl.Val.con{Bool.pick(Fl.Val, _, y, Fl.Val.opq{}), Pa.Offer.values(At.depth(x), At.bs(x), At.place(x), rest, 2n+j)} == Row.values(Fl.Val.con{y, rest}, At.mask(x), 1n+j) : Fl.Val}
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{Bool.pick(Fl.Val, Mb.Goes(At.mask(x), 1n+j), y, Fl.Val.opq{}), z}, Pa.Offer.values(At.depth(x), At.bs(x), At.place(x), rest, 2n+j), Row.values(rest, At.mask(x), 2n+j),
        values.eq(rest, x, g, 1n+j, after(j, r, At.long(x), e)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.rfl{}:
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

def holes.eq(ws: Fl.Val, +x: At, +g: At.good(x), +j: Nat, +e: {Nat.add(j, Fl.Val.length(ws)) == At.long(x) : Nat}) -> {Pa.Offer.holes(At.depth(x), At.bs(x), At.place(x), ws, 1n+j) == Row.holes(ws, At.mask(x), 1n+j) : Nc.Holes()}:
  match ws:
    case Fl.Val.con{+y, +rest}:
      +r = Fl.Val.length(rest)
      %Equal.sym(Bool, Pa.Place.needs(At.depth(x), At.bs(x), At.place(x), 1n+j), Mb.Goes(At.mask(x), 1n+j), needs(x, g, j, before(j, r, At.long(x), e))) :
        {Nc.Holes.add(_, 1n+j, Pa.Offer.holes(At.depth(x), At.bs(x), At.place(x), rest, 2n+j)) == Row.holes(Fl.Val.con{y, rest}, At.mask(x), 1n+j) : Nc.Holes()}
      Equal.cong(Nc.Holes(), Nc.Holes(), z => Nc.Holes.add(Mb.Goes(At.mask(x), 1n+j), 1n+j, z), Pa.Offer.holes(At.depth(x), At.bs(x), At.place(x), rest, 2n+j), Row.holes(rest, At.mask(x), 2n+j),
        holes.eq(rest, x, g, 1n+j, after(j, r, At.long(x), e)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.rfl{}:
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

def first.some(m: Wa.MB(), z: Wa.MB(), +t: Pa.Offer, a: {m == None{} : Wa.MB()}, b: T(Maybe.is_some(&2, Nc.Beside, z))) -> {Pa.Offer.if(Pa.Beside.first(m, z), t) == Some{t} : Maybe<&2, Pa.Offer>}:
  match m z:
    case None{} Some{_}:
      {==}
    case None{} None{}:
      K.ff({Pa.Offer.if(None{}, t) == Some{t} : Maybe<&2, Pa.Offer>}, b)
    case Some{+y} _:
      K.none.some(Nc.Beside, {Pa.Offer.if(None{}, t) == Some{t} : Maybe<&2, Pa.Offer>}, y, Equal.sym(Wa.MB(), Some{y}, None{}, a))

def some.is(m: MC(), +r: Fl.Code, e: {m == Some{r} : MC()}) -> T(Maybe.is_some(&2, Fl.Code, m)):
  %Equal.sym(MC(), m, Some{r}, e) : T(Maybe.is_some(&2, Fl.Code, _))
  {==}

def At.row(x: At) -> Pa.Offer:
  match x:
    case At{+bs, +f, +vs, +c}:
      Row.offer(f, vs, At.mask(At{bs, f, vs, c}))

# FACT: the offer of the frame is what main sends for it
def offer(x: At, +g: At.good(x)) -> {Pa.Place.offer(At.depth(x), At.bs(x), At.place(x)) == Some{At.row(x)} : Maybe<&2, Pa.Offer>}:
  match x g:
    case At{+bs, +f, +vs, +c} Tuple{+a, Tuple{+few, Tuple{+r, +q}}}:
      +y = {At{bs, f, vs, c} : At}
      +h = {(a, (few, (r, q))) : At.good(y)}
      +k = depth(c)
      +p = {At.place(y) : Pa.Place}
      +n = {1n+Fl.Val.length(vs) : Nat}
      +s = {frame.sees(y, h, [0n], {==}) : K.P2({Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : Wa.MB()}, {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(1n+k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{})) == is.cut(c, n, [0n], Cu.End.value{}) : Bool})}
      %values.eq(vs, y, h, 0n, {==}) : {Pa.Place.offer(k, bs, p) == Some{Pa.Offer{f, _, Con{0n, Row.holes(vs, At.mask(y), 1n)}}} : Maybe<&2, Pa.Offer>}
      %holes.eq(vs, y, h, 0n, {==}) : {Pa.Place.offer(k, bs, p) == Some{Pa.Offer{f, Pa.Offer.values(k, bs, p, vs, 1n), Con{0n, _}}} : Maybe<&2, Pa.Offer>}
      first.some(Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), Nc.Frame.beside(1n+k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), Pa.Offer.make(k, bs, p),
        K.p2.fst({Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : Wa.MB()}, {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(1n+k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{})) == is.cut(c, n, [0n], Cu.End.value{}) : Bool}, s),
        (%Equal.sym(Bool, Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(1n+k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{})), is.cut(c, n, [0n], Cu.End.value{}), K.p2.snd({Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : Wa.MB()}, {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(1n+k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{})) == is.cut(c, n, [0n], Cu.End.value{}) : Bool}, s)) : T(_);
          some.is(Cu.Code.cut(c, n, [0n], Cu.End.value{}), r, q)))
