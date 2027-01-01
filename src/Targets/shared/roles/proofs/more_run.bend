# The runs of a program with more blocks
# ======================================
#
# A role gets more blocks than its program (cut.bend). No code of the program names them: so each run
# of the program is one of the role too, up to where it is wrong.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/proofs/view.bend as V
import ../../../../Compiler/Native/impl.bend as Nt

def Bs() -> Data:
  List<&2, Fl.Block>

def Fs() -> Data:
  List<&2, Fl.Frame>

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def Step.is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# b is a, when a is there
def Same(a: Maybe<&2, Fl.Block>, +b: Maybe<&2, Fl.Block>) -> Type:
  match a:
    case Some{x}:
      {Some{x} == b : Maybe<&2, Fl.Block>}
    case None{}:
      Unit

# cs has the blocks of bs under their names
def Grows(+bs: Bs(), +cs: Bs()) -> Type:
  @+f: Nt.Fn -> Same(Fl.Block.find(bs, f), Fl.Block.find(cs, f))

# t is s, when s is not wrong
def Agrees(+s: Fl.Step, +t: Fl.Step) -> Type:
  F(Step.is_wrong(s)) -> {s == t : Fl.Step}

def absurd(-t: Fl.Step) -> Agrees(Fl.Step.wrong{}, t):
  n => K.ft({Fl.Step.wrong{} == t : Fl.Step}, n)

def enter(a: Maybe<&2, Fl.Block>, +b: Maybe<&2, Fl.Block>, h: Same(a, b), +w: Fl.Way, +vs: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.enter(a, w, vs, fs), Fl.Step.enter(b, w, vs, fs)):
  match a:
    case Some{+x}:
      _ => (%h : {Fl.Step.enter(Some{x}, w, vs, fs) == Fl.Step.enter(_, w, vs, fs) : Fl.Step}; {==})
    case None{}:
      absurd(Fl.Step.enter(b, w, vs, fs))

def app.enter(a: Maybe<&2, Fl.Block>, +b: Maybe<&2, Fl.Block>, h: Same(a, b), +d: Bool, +vs: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.app.enter(a, d, vs, fs), Fl.Step.app.enter(b, d, vs, fs)):
  match a:
    case Some{+x}:
      _ => (%h : {Fl.Step.app.enter(Some{x}, d, vs, fs) == Fl.Step.app.enter(_, d, vs, fs) : Fl.Step}; {==})
    case None{}:
      absurd(Fl.Step.app.enter(b, d, vs, fs))

def ret(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +v: Fl.Val, fs: Fs()) -> Agrees(Fl.Step.ret(bs, v, fs), Fl.Step.ret(cs, v, fs)):
  match fs:
    case Nil{}:
      _ => {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

def eval.two(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.eval.two(bs, t, v, fs), Fl.Step.eval.two(cs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      _ => {==}
    case None{}:
      ret(bs, cs, g, v, fs)

def eval(data: Bool, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +v: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.eval.if(data, bs, v, fs), Fl.Step.eval.if(data, cs, v, fs)):
  match data v:
    case True{} v0:
      ret(bs, cs, g, v0, fs)
    case False{} Fl.Val.exp{+f, +vs}:
      enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.exp{}, vs, fs)
    case False{} Fl.Val.lab{+k}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.lab{k}), Fl.Val.lab{k}, fs)
    case False{} Fl.Val.rfl{}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs)
    case False{} Fl.Val.opq{}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs)
    case False{} Fl.Val.tup{+q, +a, +b}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.tup{q, a, b}), Fl.Val.tup{q, a, b}, fs)
    case False{} Fl.Val.ctor{+k, +vs}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.ctor{k, vs}), Fl.Val.ctor{k, vs}, fs)
    case False{} Fl.Val.nat{+n}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.nat{n}), Fl.Val.nat{n}, fs)
    case False{} Fl.Val.u32{+x}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.u32{x}), Fl.Val.u32{x}, fs)
    case False{} Fl.Val.word{+n, +w}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.word{n, w}), Fl.Val.word{n, w}, fs)
    case False{} Fl.Val.odd{+k}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.odd{k}), Fl.Val.odd{k}, fs)
    case False{} Fl.Val.fun{+f, +vs}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.fun{f, vs}), Fl.Val.fun{f, vs}, fs)
    case False{} Fl.Val.nil{}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs)
    case False{} Fl.Val.con{+a, +b}:
      eval.two(bs, cs, g, Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, fs)

def app(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +d: Bool, f: Fl.Val, +x: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.app(bs, d, f, x, fs), Fl.Step.app(cs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{+h, +vs}:
      app.enter(Fl.Block.find(bs, h), Fl.Block.find(cs, h), g(h), d, Fl.Val.con{x, vs}, fs)
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.lab{_}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}
    case Fl.Val.nil{}:
      _ => {==}
    case Fl.Val.con{_, _}:
      _ => {==}

def apply.if(dead: Bool, t: Bool, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +f: Fl.Val, +x: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.apply.if(dead, t, bs, f, x, fs), Fl.Step.apply.if(dead, t, cs, f, x, fs)):
  match dead t:
    case True{} True{}:
      app(bs, cs, g, True{}, f, x, fs)
    case True{} False{}:
      app(bs, cs, g, True{}, f, x, fs)
    case False{} False{}:
      app(bs, cs, g, False{}, f, x, fs)
    case False{} True{}:
      _ => {==}

# the list of the arguments q, x and more
def apply.lab(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, y: Fl.Val, +fs: Fs()) ->
  Agrees(Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs), Fl.Step.apply(cs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+x, +rest}:
      apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, cs, g, f, x, Fl.Step.apply.rest(t, rest, fs))
    case Fl.Val.fun{_, _}:
      _ => {==}
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.lab{_}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}
    case Fl.Val.nil{}:
      _ => {==}

def apply.con(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +t: Bool, +f: Fl.Val, a: Fl.Val, +y: Fl.Val, +fs: Fs()) ->
  Agrees(Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs), Fl.Step.apply(cs, t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      apply.lab(bs, cs, g, t, f, q, y, fs)
    case Fl.Val.con{_, _}:
      _ => {==}
    case Fl.Val.fun{_, _}:
      _ => {==}
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}
    case Fl.Val.nil{}:
      _ => {==}

def apply(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: Fs()) -> Agrees(Fl.Step.apply(bs, t, f, xs, fs), Fl.Step.apply(cs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      ret(bs, cs, g, f, fs)
    case Fl.Val.con{+a, +y}:
      apply.con(bs, cs, g, t, f, a, y, fs)
    case Fl.Val.lab{_}:
      _ => {==}
    case Fl.Val.fun{_, _}:
      _ => {==}
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}

def min.of(m: Maybe<Bk.Term>, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +fs: Fs()) -> Agrees(Fl.Step.min.of(m, bs, fs), Fl.Step.min.of(m, cs, fs)):
  match m:
    case Some{Bk.Term.Lab{+k}}:
      ret(bs, cs, g, Fl.Val.lab{k}, fs)
    case Some{Bk.Term.Var{_}}:
      _ => {==}
    case Some{Bk.Term.Ref{_}}:
      _ => {==}
    case Some{Bk.Term.Ann{_, _}}:
      _ => {==}
    case Some{Bk.Term.Let{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Typ{_}}:
      _ => {==}
    case Some{Bk.Term.Min{_, _}}:
      _ => {==}
    case Some{Bk.Term.All{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Lam{_, _}}:
      _ => {==}
    case Some{Bk.Term.App{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Prj{_}}:
      _ => {==}
    case Some{Bk.Term.Enu{_}}:
      _ => {==}
    case Some{Bk.Term.Mat{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Efq{}}:
      _ => {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      _ => {==}
    case Some{Bk.Term.Rfl{}}:
      _ => {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      _ => {==}
    case None{}:
      _ => {==}

def with(m: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Step, -l: Fl.Val -> Fl.Step, h: @+v: Fl.Val -> Agrees(k(v), l(v))) -> Agrees(Fl.Step.with(m, k), Fl.Step.with(m, l)):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      _ => {==}

def with2(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -k: Fl.Val -> Fl.Val -> Fl.Step, -l: Fl.Val -> Fl.Val -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> Agrees(k(v)(w), l(v)(w))) ->
  Agrees(Fl.Step.with2(m, n, k), Fl.Step.with2(m, n, l)):
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      _ => {==}
    case None{} Some{_}:
      _ => {==}
    case None{} None{}:
      _ => {==}

def min.lab(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +fs: Fs()) -> Agrees(Fl.Step.min(Fl.Val.lab{i}, b, bs, fs), Fl.Step.min(Fl.Val.lab{i}, b, cs, fs)):
  match b:
    case Fl.Val.lab{+j}:
      min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, cs, g, fs)
    case Fl.Val.fun{_, _}:
      _ => {==}
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}
    case Fl.Val.nil{}:
      _ => {==}
    case Fl.Val.con{_, _}:
      _ => {==}

def min(a: Fl.Val, +b: Fl.Val, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +fs: Fs()) -> Agrees(Fl.Step.min(a, b, bs, fs), Fl.Step.min(a, b, cs, fs)):
  match a:
    case Fl.Val.lab{+i}:
      min.lab(i, b, bs, cs, g, fs)
    case Fl.Val.fun{_, _}:
      _ => {==}
    case Fl.Val.exp{_, _}:
      _ => {==}
    case Fl.Val.rfl{}:
      _ => {==}
    case Fl.Val.opq{}:
      _ => {==}
    case Fl.Val.tup{_, _, _}:
      _ => {==}
    case Fl.Val.ctor{_, _}:
      _ => {==}
    case Fl.Val.nat{_}:
      _ => {==}
    case Fl.Val.u32{_}:
      _ => {==}
    case Fl.Val.word{_, _}:
      _ => {==}
    case Fl.Val.odd{_}:
      _ => {==}
    case Fl.Val.nil{}:
      _ => {==}
    case Fl.Val.con{_, _}:
      _ => {==}

def act(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), c: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Agrees(Fl.State.step.of(bs, Fl.State{c, e, fs}), Fl.State.step.of(cs, Fl.State{c, e, fs})):
  match c:
    case Fl.Code.ret{+a}:
      with(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, fs), v => Fl.Step.ret(cs, v, fs), +v => ret(bs, cs, g, v, fs))
    case Fl.Code.eval{+a}:
      with(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, fs), v => Fl.Step.eval(cs, v, fs), +v => eval(Fl.Val.is_data(v), bs, cs, g, v, fs))
    case Fl.Code.app{+d, +f, +x}:
      with2(Fl.Atom.val(e, f), Fl.Atom.val(e, x), h => y => Fl.Step.app(bs, d, h, y, fs), h => y => Fl.Step.app(cs, d, h, y, fs), +h => +y => app(bs, cs, g, d, h, y, fs))
    case Fl.Code.apply{+t, +f, +p}:
      with2(Fl.Atom.val(e, f), Fl.Atom.val(e, p), h => xs => Fl.Step.apply(bs, t, h, xs, fs), h => xs => Fl.Step.apply(cs, t, h, xs, fs), +h => +xs => apply(bs, cs, g, t, h, xs, fs))
    case Fl.Code.jump{+f, +as}:
      with(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs), vs => Fl.Step.enter(Fl.Block.find(cs, f), Fl.Way.run{}, vs, fs),
        +vs => enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.run{}, vs, fs))
    case Fl.Code.min{+a, +b}:
      with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.min(x, y, bs, fs), x => y => Fl.Step.min(x, y, cs, fs), +x => +y => min(x, y, bs, cs, g, fs))
    case Fl.Code.op{_, _}:
      _ => {==}
    case Fl.Code.push{_, _, _}:
      _ => {==}
    case Fl.Code.open{_, _}:
      _ => {==}
    case Fl.Code.split{_, _, _}:
      _ => {==}
    case Fl.Code.unpair{_, _}:
      _ => {==}
    case Fl.Code.pair{_, _, _}:
      _ => {==}
    case Fl.Code.data{_, _}:
      _ => {==}
    case Fl.Code.rfl{_, _}:
      _ => {==}
    case Fl.Code.mat{_, _, _, _}:
      _ => {==}
    case Fl.Code.norm{_, _}:
      _ => {==}
    case Fl.Code.more{_, _, _}:
      _ => {==}
    case Fl.Code.arm{_, _, _, _, _, _}:
      _ => {==}
    case Fl.Code.num{_, _, _, _}:
      _ => {==}
    case Fl.Code.test{_, _, _, _, _}:
      _ => {==}
    case Fl.Code.len{_, _, _}:
      _ => {==}
    case Fl.Code.at{_, _, _, _, _}:
      _ => {==}
    case Fl.Code.put{_, _, _, _, _, _}:
      _ => {==}
    case Fl.Code.stuck{}:
      _ => {==}

def step.if(b: Bool, +bs: Bs(), +cs: Bs(), g: Grows(bs, cs), +c: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Agrees(Fl.State.step.if(b, bs, Fl.State{c, e, fs}), Fl.State.step.if(b, cs, Fl.State{c, e, fs})):
  match b:
    case True{}:
      act(bs, cs, g, c, e, fs)
    case False{}:
      absurd(Fl.Step.wrong{})

def step(+bs: Bs(), +cs: Bs(), g: Grows(bs, cs), s: Fl.State) -> Agrees(Fl.State.step(bs, s), Fl.State.step(cs, s)):
  match s:
    case Fl.State{+c, +e, +fs}:
      step.if(Fl.State.is_fine(Fl.State{c, e, fs}), bs, cs, g, c, e, fs)

def run.wrong(n: Nat, +bs: Bs()) -> {Fl.State.run(n, bs, Fl.Step.wrong{}) == Fl.Step.wrong{} : Fl.Step}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the step before a run that is not wrong is not wrong
def run.on(b: Bool, +n: Nat, +bs: Bs(), t: Fl.Step, +e: {Step.is_wrong(t) == b : Bool}, h: F(Step.is_wrong(Fl.State.run(n, bs, t)))) -> F(b):
  match b t:
    case False{} _:
      {==}
    case True{} Fl.Step.wrong{}:
      (%run.wrong(n, bs) : F(Step.is_wrong(_)); h)
    case True{} Fl.Step.next{_}:
      K.ff(F(True{}), e)
    case True{} Fl.Step.done{_}:
      K.ff(F(True{}), e)
    case True{} Fl.Step.stuck{}:
      K.ff(F(True{}), e)

def More(+bs: Bs(), +ms: Bs()) -> Bs():
  List.append(&2, Fl.Block, bs, ms)

def find.if(b: Bool, +x: Fl.Block, +bs: Bs(), +ms: Bs(), +f: Nt.Fn, h: Same(Fl.Block.find(bs, f), Fl.Block.find(More(bs, ms), f))) ->
  Same(Fl.Block.find.if(b, x, u => Fl.Block.find(bs, f)), Fl.Block.find.if(b, x, u => Fl.Block.find(More(bs, ms), f))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def grows(bs: Bs(), +ms: Bs(), +f: Nt.Fn) -> Same(Fl.Block.find(bs, f), Fl.Block.find(More(bs, ms), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      find.if(Nt.Fn.is_eq(g, f), Fl.Block{g, w, n, c}, rest, ms, f, grows(rest, ms, f))

# a run of bs that is not wrong is one of the program with the blocks ms after bs
def run(n: Nat, +bs: Bs(), +ms: Bs(), t: Fl.Step) -> Agrees(Fl.State.run(n, bs, t), Fl.State.run(n, More(bs, ms), t)):
  match n t:
    case 0n Fl.Step.next{_}:
      _ => {==}
    case 1n++m Fl.Step.next{+s}:
      +h => (%step(bs, More(bs, ms), +f => grows(bs, ms, f), s, run.on(Step.is_wrong(Fl.State.step(bs, s)), m, bs, Fl.State.step(bs, s), {==}, h)) : {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.State.run(m, More(bs, ms), _) : Fl.Step};
        run(m, bs, ms, Fl.State.step(bs, s), h))
    case _ Fl.Step.done{_}:
      _ => {==}
    case _ Fl.Step.stuck{}:
      _ => {==}
    case _ Fl.Step.wrong{}:
      _ => {==}
