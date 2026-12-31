# The walk to B, with holes and with the real values
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./terms.bend as Te
import ./acts.bend as Ac
import ./scan.bend as Sc

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def On(js: Ac.Fs(), fs: Ac.Fs()) -> Ac.Fs():
  List.append(&2, Fl.Frame, js, fs)

def St(c: Fl.Code, e: Fl.Val, fs: Ac.Fs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, fs}}

# r is b with other values in the holes
def Like(b: Nc.Beside, r: Nc.Beside) -> Data:
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, _} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, _}:
      K.P2({c == d : Fl.Code}, K.P2({hs == hs2 : Nc.Holes()}, K.P2({g == h : Nt.Fn}, K.P2({gs == gs2 : Nc.Holes()},
        K.P2(A.Same(hs, e, u), A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}))))))

def Start(+r: Nc.Beside, fs: Ac.Fs()) -> Fl.Step:
  Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))

# from the state c, u on the frames js: g is false and it is wrong after k steps
def Gone(+k: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs()) -> Type:
  {g == False{} : Bool} & (@+fs: Ac.Fs() -> {Fl.State.run(k, bs, St(c, u, On(js, fs))) == Fl.Step.wrong{} : Fl.Step})

# or it finds r, which is like b, and comes to it
def Reached(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside) -> Type:
  Sigma<Nc.Beside, r => ({Nc.Beside.find(k, bs, St(c, u, js), hs) == Some{r} : MB()} & Like(b, r) &
    (@+fs: Ac.Fs() -> A.Ex(Nat, n => {Fl.State.run(n, bs, St(c, u, On(js, fs))) == Start(r, fs) : Fl.Step})))>

def Walked(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside) -> Type:
  Either<Gone(k, bs, g, c, u, js), Reached(k, bs, hs, c, u, js, b)>

def Dies.if(b: Bool, X: Data, Y: Data) -> Data:
  match b:
    case True{}:
      X
    case False{}:
      Y

# the step s is a state t on the frames fs, and f of t holds
def Dies.at(s: Fl.Step, +fs: Ac.Fs(), -f: Fl.State -> Data) -> Data:
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +js}}:
      K.P2(A.Ex(Ac.Fs(), us => {js == On(us, fs) : Ac.Fs()}), f(Fl.State{c, e, js}))
    case _:
      {False{} == True{} : Bool}

# As Gone, and before it is wrong it stays above the frames fs: a step of the k ones goes to wrong, and those before it are states on fs
def Dies(k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +fs: Ac.Fs()) -> Data:
  match k:
    case 0n:
      {False{} == True{} : Bool}
    case 1n+(+m):
      Dies.at(s, fs, t => A.Ex(Bool, b => Dies.if(b, {Fl.State.step(bs, t) == Fl.Step.wrong{} : Fl.Step}, Dies(m, bs, Fl.State.step(bs, t), fs))))

def Fallen(+k: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs()) -> Type:
  {g == False{} : Bool} & (@+fs: Ac.Fs() -> Dies(k, bs, St(c, u, On(js, fs)), fs))

def Walks(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside) -> Type:
  Either<Fallen(k, bs, g, c, u, js), Reached(k, bs, hs, c, u, js, b)>

# The step before
# ---------------

def Runs(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def run.wrong(m: Nat, +bs: List<&2, Fl.Block>) -> {Fl.State.run(m, bs, Fl.Step.wrong{}) == Fl.Step.wrong{} : Fl.Step}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.up(+bs: List<&2, Fl.Block>, +s: Fl.State, +t: Fl.Step, +z: Fl.Step, e: {Fl.State.step(bs, s) == t : Fl.Step}, h: A.Ex(Nat, n => {Fl.State.run(n, bs, t) == z : Fl.Step})) ->
  A.Ex(Nat, n => {Fl.State.run(n, bs, Fl.Step.next{s}) == z : Fl.Step}):
  (+n, q) = h
  (1n+n, (%Equal.sym(Fl.Step, Fl.State.step(bs, s), t, e) : {Fl.State.run(n, bs, _) == z : Fl.Step}; q))

# then it is wrong after k steps
def dies.if(b: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, h: Dies.if(b, {s == Fl.Step.wrong{} : Fl.Step}, {Fl.State.run(m, bs, s) == Fl.Step.wrong{} : Fl.Step})) -> {Fl.State.run(m, bs, s) == Fl.Step.wrong{} : Fl.Step}:
  match b:
    case True{}:
      %Equal.sym(Fl.Step, s, Fl.Step.wrong{}, h) : {Fl.State.run(m, bs, _) == Fl.Step.wrong{} : Fl.Step}
      run.wrong(m, bs)
    case False{}:
      h

def dies.both(b: Bool, -X: Data, -Y: Data, -Z: Data, h: Dies.if(b, X, Y), f: Y -> Z) -> Dies.if(b, X, Z):
  match b:
    case True{}:
      h
    case False{}:
      f(h)

def dies.wrong(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +fs: Ac.Fs(), h: Dies(k, bs, s, fs)) -> {Fl.State.run(k, bs, s) == Fl.Step.wrong{} : Fl.Step}:
  match k s:
    case 0n +s0:
      K.ff({s0 == Fl.Step.wrong{} : Fl.Step}, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      (_, d) = h
      (+b, g) = d
      dies.if(b, m, bs, Fl.State.step(bs, Fl.State{c, e, js}), dies.both(b, {Fl.State.step(bs, Fl.State{c, e, js}) == Fl.Step.wrong{} : Fl.Step}, Dies(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), fs), {Fl.State.run(m, bs, Fl.State.step(bs, Fl.State{c, e, js})) == Fl.Step.wrong{} : Fl.Step}, g,
        x => dies.wrong(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), fs, x)))
    case 1n+(+m) Fl.Step.done{+v}:
      K.ff({Fl.State.run(1n+m, bs, Fl.Step.done{v}) == Fl.Step.wrong{} : Fl.Step}, h)
    case 1n+(+m) Fl.Step.stuck{}:
      K.ff({Fl.State.run(1n+m, bs, Fl.Step.stuck{}) == Fl.Step.wrong{} : Fl.Step}, h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.ff({Fl.State.run(1n+m, bs, Fl.Step.wrong{}) == Fl.Step.wrong{} : Fl.Step}, h)

def walks.walked(+k: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, h: Walks(k, bs, hs, g, c, u, js, b)) -> Walked(k, bs, hs, g, c, u, js, b):
  match h:
    case Inl{x}:
      (e, r) = x
      Inl{(e, +fs => dies.wrong(k, bs, St(c, u, On(js, fs)), fs, r(fs)))}
    case Inr{r}:
      Inr{r}

def reached.up(+m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +hs2: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +u2: Fl.Val, +js2: Ac.Fs(), +b: Nc.Beside,
  f: {Nc.Beside.find(1n+m, bs, St(c, u, js), hs) == Nc.Beside.find(m, bs, St(c2, u2, js2), hs2) : MB()},
  w: @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, u, On(js, fs)}) == St(c2, u2, On(js2, fs)) : Fl.Step}, r: Reached(m, bs, hs2, c2, u2, js2, b)) -> Reached(1n+m, bs, hs, c, u, js, b):
  (+x, (q, (l, g))) = r
  (x, (Equal.trans(MB(), Nc.Beside.find(1n+m, bs, St(c, u, js), hs), Nc.Beside.find(m, bs, St(c2, u2, js2), hs2), Some{x}, f, q),
    (l, +fs => run.up(bs, Fl.State{c, u, On(js, fs)}, St(c2, u2, On(js2, fs)), Start(x, fs), w(fs), g(fs)))))

def walked.up(+m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +hs2: Nc.Holes(), +g: Bool, +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +u2: Fl.Val, +js2: Ac.Fs(), +b: Nc.Beside,
  f: {Nc.Beside.find(1n+m, bs, St(c, u, js), hs) == Nc.Beside.find(m, bs, St(c2, u2, js2), hs2) : MB()},
  w: @+fs: Ac.Fs() -> {Fl.State.step(bs, Fl.State{c, u, On(js, fs)}) == St(c2, u2, On(js2, fs)) : Fl.Step}, h: Walks(m, bs, hs2, g, c2, u2, js2, b)) -> Walks(1n+m, bs, hs, g, c, u, js, b):
  match h:
    case Inl{x}:
      (e, r) = x
      Inl{(e, +fs => ((js, {==}), (False{}, (%Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, u, On(js, fs)}), St(c2, u2, On(js2, fs)), w(fs)) : Dies(m, bs, _, fs); r(fs)))))}
    case Inr{r}:
      Inr{reached.up(m, bs, hs, hs2, c, u, js, c2, u2, js2, b, f, w, r)}

# no B is found from an end
def find.stuck(m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes()) -> {Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs) == None{} : MB()}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def find.wrong(m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes()) -> {Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs) == None{} : MB()}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def not.found(-G: Type, -x: MB(), -y: MB(), -b: Nc.Beside, e: {x == y : MB()}, n: {y == None{} : MB()}, h: {x == Some{b} : MB()}) -> G:
  K.none.some(Nc.Beside, G, b, Equal.trans(MB(), None{}, x, Some{b}, Equal.sym(MB(), x, None{}, Equal.trans(MB(), x, y, None{}, e, n)), h))

# what is known where the walk is: b is found with holes, and u is like e
def Walk(+m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+u: Fl.Val -> @+js: Ac.Fs() -> @+js2: Ac.Fs() -> A.Same(hs, e, u) -> Te.Terms(g, e, u) ->
    {Nc.Beside.find(m, bs, St(c, e, js), hs) == Some{b} : MB()} -> Walks(m, bs, hs, g, c, u, js2, b)

# An instruction that uses no hole
# --------------------------------

def nexts.none(c: Fl.Code) -> Ac.Nexts(c, Ac.Want.none{}):
  match c:
    case Fl.Code.mat{_, _, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.arm{_, _, _, _, _, _}:
      (Unit{}, (Unit{}, Unit{}))
    case Fl.Code.more{_, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.num{_, _, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.test{_, _, _, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.len{_, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.at{_, _, _, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.put{_, _, _, _, _, _}:
      (Unit{}, Unit{})
    case Fl.Code.op{_, _}:
      Unit{}
    case Fl.Code.push{_, _, _}:
      Unit{}
    case Fl.Code.open{_, _}:
      Unit{}
    case Fl.Code.split{_, _, _}:
      Unit{}
    case Fl.Code.unpair{_, _}:
      Unit{}
    case Fl.Code.pair{_, _, _}:
      Unit{}
    case Fl.Code.data{_, _}:
      Unit{}
    case Fl.Code.rfl{_, _}:
      Unit{}
    case Fl.Code.norm{_, _}:
      Unit{}
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.jump{_, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

def None.good() -> Fl.Code -> Nat -> Data:
  c0 => k0 => Ac.Good(Ac.Want.none{}, c0, k0)

def act.of(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e: Fl.Val, i: Ac.Instr(bs, c, hs, e, None.good())) -> Ac.Act:
  (o, _) = i
  o

def act.eq(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e: Fl.Val, i: Ac.Instr(bs, c, hs, e, None.good()), +u: Fl.Val, s: A.Same(hs, e, u), +fs: Ac.Fs()) ->
  {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(act.of(bs, c, hs, e, i), u, fs) : Fl.Step}:
  (_, r) = i
  (_, g) = r
  g(u, s, fs)

# what the instruction c does with e
def Does(+bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs))) -> Ac.Act:
  act.of(bs, c, hs, e, Ac.inner(bs, hs, e, Ac.Want.none{}, c, t, nexts.none(c)))

def does(+bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, q: {Does(bs, c, hs, e, t) == o : Ac.Act}, +u: Fl.Val, s: A.Same(hs, e, u), +fs: Ac.Fs()) ->
  {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(o, u, fs) : Fl.Step}:
  %q : {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(_, u, fs) : Fl.Step}
  act.eq(bs, c, hs, e, Ac.inner(bs, hs, e, Ac.Want.none{}, c, t, nexts.none(c)), u, s, fs)

# the walk goes one step on, with the same holes
def Goes(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes()) -> Type:
  @+e: Fl.Val -> @+js: Ac.Fs() -> {Nc.Beside.find(1n+m, bs, St(c, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs) : MB()}

def goes(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +t: A.T(Ac.Head(c, hs)), +e: Fl.Val, +js: Ac.Fs()) ->
  {Nc.Beside.find(1n+m, bs, St(c, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs) : MB()}:
  match c:
    case Fl.Code.op{+o, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.op{o, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.push{+f, +as, +d}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.push{f, as, d}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, d}, e, js}), hs) : MB()}, t)
    case Fl.Code.open{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.open{a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.split{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.split{z, a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.unpair{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.unpair{a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.pair{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.pair{z, a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.data{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.data{a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.rfl{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.rfl{a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.mat{+a, +k, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.mat{a, k, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.norm{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.norm{a, d}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.arm{+a, +k, +n, +h, +o, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.arm{a, k, n, h, o, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.more{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.more{a, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.num{+z, +a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.num{z, a, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.test{+r, +a, +b, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.test{r, a, b, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.len{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.len{a, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.at{+a, +n, +i, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.at{a, n, i, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.put{+a, +n, +i, +x, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.put{a, n, i, x, h, w}, hs), True{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, w}, e, js}), hs3)) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, w}, e, js}), hs) : MB()}
      {==}
    case Fl.Code.ret{+a}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.ret{a}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js}), hs) : MB()}, t)
    case Fl.Code.eval{+a}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.eval{a}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, js}), hs) : MB()}, t)
    case Fl.Code.app{+z, +a, +b}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.app{z, a, b}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.app{z, a, b}, e, js}), hs) : MB()}, t)
    case Fl.Code.apply{+z, +a, +b}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.apply{z, a, b}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.apply{z, a, b}, e, js}), hs) : MB()}, t)
    case Fl.Code.jump{+f, +as}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.jump{f, as}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.jump{f, as}, e, js}), hs) : MB()}, t)
    case Fl.Code.min{+a, +b}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.min{a, b}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, js}), hs) : MB()}, t)
    case Fl.Code.stuck{}:
      K.ff({Nc.Beside.find(1n+m, bs, St(Fl.Code.stuck{}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, js}), hs) : MB()}, t)

def find.act(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, q: {Does(bs, c, hs, e, t) == o : Ac.Act}, +u: Fl.Val, s: A.Same(hs, e, u), +js: Ac.Fs()) ->
  {Nc.Beside.find(1n+m, bs, St(c, u, js), hs) == Nc.Beside.find(m, bs, Ac.Act.step(o, u, js), hs) : MB()}:
  %does(bs, c, hs, e, t, o, q, u, s, js) : {Nc.Beside.find(1n+m, bs, St(c, u, js), hs) == Nc.Beside.find(m, bs, _, hs) : MB()}
  goes(c, m, bs, hs, t, u, js)

def found.on(-x: MB(), -y: MB(), -b: Nc.Beside, e: {x == y : MB()}, h: {x == Some{b} : MB()}) -> {y == Some{b} : MB()}:
  Equal.trans(MB(), y, x, Some{b}, Equal.sym(MB(), x, y, e), h)

def act.walk(o: Ac.Act, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +t: A.T(Ac.Head(c, hs)),
  +q: {Does(bs, c, hs, e, t) == o : Ac.Act}, +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), h: {Nc.Beside.find(1n+m, bs, St(c, e, js), hs) == Some{b} : MB()}, ih: Walk(m, bs, g, b)) ->
  Walks(1n+m, bs, hs, g, c, u, js2, b):
  match o:
    case Ac.Act.stay{+d}:
      walked.up(m, bs, hs, hs, g, c, u, js2, d, u, js2, b, find.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, u, s, js2), +fs => does(bs, c, hs, e, t, Ac.Act.stay{d}, q, u, s, On(js2, fs)),
        ih(d, hs, e, u, js, js2, s, ts, found.on(Nc.Beside.find(1n+m, bs, St(c, e, js), hs), Nc.Beside.find(m, bs, St(d, e, js), hs), b, find.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.bind{+d, +vs}:
      walked.up(m, bs, hs, hs, g, c, u, js2, d, Fl.Val.append(u, vs), js2, b, find.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, u, s, js2), +fs => does(bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, u, s, On(js2, fs)),
        ih(d, hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs), js, js2, A.same.append(hs, e, u, vs, s), Te.terms.append(g, e, u, vs, A.same.length(hs, e, u, s), ts),
          found.on(Nc.Beside.find(1n+m, bs, St(c, e, js), hs), Nc.Beside.find(m, bs, St(d, Fl.Val.append(e, vs), js), hs), b, find.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.stuck{}:
      not.found(Walks(1n+m, bs, hs, g, c, u, js2, b), Nc.Beside.find(1n+m, bs, St(c, e, js), hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), b, find.act(m, bs, c, hs, e, t, Ac.Act.stuck{}, q, e, A.same.refl(hs, e), js), find.stuck(m, bs, hs), h)
    case Ac.Act.wrong{}:
      not.found(Walks(1n+m, bs, hs, g, c, u, js2, b), Nc.Beside.find(1n+m, bs, St(c, e, js), hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), b, find.act(m, bs, c, hs, e, t, Ac.Act.wrong{}, q, e, A.same.refl(hs, e), js), find.wrong(m, bs, hs), h)
