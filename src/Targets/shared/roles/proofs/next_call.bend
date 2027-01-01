# Which call follows a call of the runtime
# ========================================
#
# Between two blocks the runtime evaluates a value (eval) and calls a function (apply, call). Here it is said which call follows, for
# any blocks: so it holds for a role and for its source program at once. Either both calls make the same step (Pass), or the
# first one makes one step more, to a state that evaluates a value (Step).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/sim_rkit.bend as Rk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th

def Bs() -> Data:
  List<&2, Fl.Block>

# the program stops there
def Halts(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.stuck{}:
      Unit
    case Fl.Step.wrong{}:
      Unit
    case _:
      Empty

# what t says of the step s, in the blocks bs
def Is.then(+bs: Bs(), t: Th.Then, +s: Fl.Step) -> Data:
  match t:
    case Th.Then.pass{+d}:
      {s == Ss.Call.step(bs, d) : Fl.Step}
    case Th.Then.eval{+v, +fs}:
      {s == Fl.Step.next{Rk.Eval.state(v, fs)} : Fl.Step}
    case Th.Then.none{}:
      Halts(s)

def pair.then(z: Bool, +bs: Bs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.Pair.then(z, q, a, b, fs), Fl.Step.eval.pair(z, q, a, b, fs)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def two.then(t: Maybe<&2, Fl.Two>, +bs: Bs(), +v: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.Two.then(t, v, fs), Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair.then(Cd.Quan.is_dead(q), bs, q, a, b, fs)
    case None{}:
      Rk.give.step(bs, v, fs)

def not.then(v: Fl.Val, +bs: Bs(), +fs: Th.Fms()) -> Is.then(bs, Th.Not.then(v, fs), Fl.Step.eval.if(False{}, bs, v, fs)):
  match v:
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.lab{+a}:
      two.then(Fl.Val.two(Fl.Val.lab{a}), bs, Fl.Val.lab{a}, fs)
    case Fl.Val.rfl{}:
      two.then(Fl.Val.two(Fl.Val.rfl{}), bs, Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      two.then(Fl.Val.two(Fl.Val.opq{}), bs, Fl.Val.opq{}, fs)
    case Fl.Val.tup{+a, +b, +c}:
      two.then(Fl.Val.two(Fl.Val.tup{a, b, c}), bs, Fl.Val.tup{a, b, c}, fs)
    case Fl.Val.ctor{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.ctor{a, b}), bs, Fl.Val.ctor{a, b}, fs)
    case Fl.Val.nat{+a}:
      two.then(Fl.Val.two(Fl.Val.nat{a}), bs, Fl.Val.nat{a}, fs)
    case Fl.Val.u32{+a}:
      two.then(Fl.Val.two(Fl.Val.u32{a}), bs, Fl.Val.u32{a}, fs)
    case Fl.Val.word{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.word{a, b}), bs, Fl.Val.word{a, b}, fs)
    case Fl.Val.odd{+a}:
      two.then(Fl.Val.two(Fl.Val.odd{a}), bs, Fl.Val.odd{a}, fs)
    case Fl.Val.fun{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.fun{a, b}), bs, Fl.Val.fun{a, b}, fs)
    case Fl.Val.nil{}:
      two.then(Fl.Val.two(Fl.Val.nil{}), bs, Fl.Val.nil{}, fs)
    case Fl.Val.con{+a, +b}:
      two.then(Fl.Val.two(Fl.Val.con{a, b}), bs, Fl.Val.con{a, b}, fs)

def eval.then(z: Bool, +bs: Bs(), +v: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.Eval.then(z, v, fs), Fl.Step.eval.if(z, bs, v, fs)):
  match z:
    case True{}:
      Rk.give.step(bs, v, fs)
    case False{}:
      not.then(v, bs, fs)

def app.then(f: Fl.Val, +bs: Bs(), +d: Bool, +x: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.App.then(d, f, x, fs), Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      {==}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def apply.then(z: Bool, t: Bool, +bs: Bs(), +f: Fl.Val, +x: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.Apply.then(z, t, f, x, fs), Fl.Step.apply.if(z, t, bs, f, x, fs)):
  match z t:
    case True{} True{}:
      app.then(f, bs, True{}, x, fs)
    case True{} False{}:
      app.then(f, bs, True{}, x, fs)
    case False{} False{}:
      app.then(f, bs, False{}, x, fs)
    case False{} True{}:
      {==}

def lab.then(y: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: Th.Fms()) -> Is.then(bs, Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs), Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+x, +rest}:
      {==}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def con.then(a: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.List.then(t, f, Fl.Val.con{a, y}, fs), Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      lab.then(y, bs, t, f, q, fs)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def list.then(xs: Fl.Val, +bs: Bs(), +t: Bool, +f: Fl.Val, +fs: Th.Fms()) -> Is.then(bs, Th.List.then(t, f, xs, fs), Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      Rk.give.step(bs, f, fs)
    case Fl.Val.con{+a, +y}:
      con.then(a, bs, t, f, y, fs)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def Says(+bs: Bs(), c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Unit
    case Ss.Call.block{_, _, _, _}:
      Unit
    case +d:
      Is.then(bs, Th.Call.then(d), Ss.Call.step(bs, d))

# LAW: Call.then says what follows a call c of the runtime, whatever the blocks are
def the_next_call(+bs: Bs(), c: Ss.Call) -> Says(bs, c):
  match c:
    case Ss.Call.eval{+v, +fs}:
      eval.then(Fl.Val.is_data(v), bs, v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list.then(xs, bs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      apply.then(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs)
    case Ss.Call.done{+v}:
      Unit{}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Unit{}

# LAW: the state that evaluates v is the end of a block, and calls Eval.call
def the_tail_of_eval(+v: Fl.Val, +fs: Th.Fms()) -> {Ss.Tail.call(Rk.Eval.state(v, fs)) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, fs)} : Ta.MC()}:
  {==}
