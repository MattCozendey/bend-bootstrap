# selection: which call follows a call of the runtime
# ===================================================
#
# Between two blocks the runtime evaluates a value (eval) and calls a function (apply, call). Call.then says what follows, and it does
# not ask for the blocks. The law round (sim_round.bend) uses it to say which call the low language makes.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_spec.bend as Ss

def Fms() -> Data:
  List<&2, Fl.Frame>

type Then is Data:
  # the call d does the same
  Then.pass{d: Ss.Call}
  # one step to the state that evaluates v on the frames fs
  Then.eval{v: Fl.Val, fs: List<&2, Fl.Frame>}
  # a block, or the program is stuck or wrong
  Then.none{}

def Pair.then(dead: Bool, q: Bk.Quan, a: Fl.Val, b: Fl.Val, fs: Fms()) -> Then:
  match dead:
    case True{}:
      Then.eval{b, Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}, fs}}
    case False{}:
      Then.eval{a, Con{Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}}, fs}}

def Two.then(t: Maybe<&2, Fl.Two>, v: Fl.Val, fs: Fms()) -> Then:
  match t:
    case Some{Fl.Two{+q, a, b}}:
      Pair.then(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      Then.pass{Ss.Give.call(v, fs)}

# a value that is Data goes to the frames, and a thunk is entered; else its pair is evaluated
def Not.then(v: Fl.Val, fs: Fms()) -> Then:
  match v:
    case Fl.Val.exp{f, vs}:
      Then.pass{Ss.Call.block{f, Fl.Way.exp{}, vs, fs}}
    case +v0:
      Two.then(Fl.Val.two(v0), v0, fs)

def App.then(d: Bool, f: Fl.Val, x: Fl.Val, fs: Fms()) -> Then:
  match f:
    case Fl.Val.fun{g, vs}:
      Then.pass{Ss.Call.block{g, Fl.Way.fun{d}, Fl.Val.con{x, vs}, fs}}
    case _:
      Then.none{}

def Apply.then(dead: Bool, t: Bool, f: Fl.Val, x: Fl.Val, fs: Fms()) -> Then:
  match dead t:
    case True{} _:
      App.then(True{}, f, x, fs)
    case False{} False{}:
      App.then(False{}, f, x, fs)
    case False{} True{}:
      Then.eval{x, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}}, fs}}

def List.then(+t: Bool, f: Fl.Val, xs: Fl.Val, fs: Fms()) -> Then:
  match xs:
    case Fl.Val.nil{}:
      Then.pass{Ss.Give.call(f, fs)}
    case Fl.Val.con{Fl.Val.lab{q}, Fl.Val.con{x, rest}}:
      Then.pass{Ss.Call.call{t, q, f, x, Fl.Step.apply.rest(t, rest, fs)}}
    case _:
      Then.none{}

def Eval.then(data: Bool, +v: Fl.Val, fs: Fms()) -> Then:
  match data:
    case True{}:
      Then.pass{Ss.Give.call(v, fs)}
    case False{}:
      Not.then(v, fs)

def Call.then(c: Ss.Call) -> Then:
  match c:
    case Ss.Call.eval{+v, fs}:
      Eval.then(Fl.Val.is_data(v), v, fs)
    case Ss.Call.apply{t, f, xs, fs}:
      List.then(t, f, xs, fs)
    case Ss.Call.call{t, q, f, x, fs}:
      Apply.then(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)
    case _:
      Then.none{}

# the state that evaluates v, and nothing else
def Eval.state(v: Fl.Val, fs: Fms()) -> Fl.State:
  Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}

def Pair.val(k: List<&2, Word(8n)>, vs: Fl.Val) -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}

# the call c goes over into d: whatever the blocks are, both do the same. A constructor that is no Data is made a pair first
def Goes.over(+c: Ss.Call, +d: Ss.Call) -> Data:
  Gc.Alt({Call.then(c) == Then.pass{d} : Then}, Hp.Ex(List<&2, Word(8n)>, +k => Hp.Ex(Fl.Val, +vs => Hp.Ex(Fms(), +fs => Gc.And({c == Ss.Call.eval{Fl.Val.ctor{k, vs}, fs} : Ss.Call}, Gc.And({d == Ss.Call.eval{Pair.val(k, vs), fs} : Ss.Call},
    Gc.And({Fl.Val.is_data(Fl.Val.ctor{k, vs}) == False{} : Bool}, {Fl.Val.is_data(Pair.val(k, vs)) == False{} : Bool})))))))

# the state s calls d: d is its call at the end of a block, or s evaluates a value and d is Rt.eval of it
def Ends.in(+s: Fl.State, +d: Ss.Call) -> Data:
  Gc.Alt({Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, Hp.Ex(Fl.Val, v => Hp.Ex(Fms(), fs => Gc.And({s == Eval.state(v, fs) : Fl.State}, {d == Ss.Call.eval{v, fs} : Ss.Call}))))
