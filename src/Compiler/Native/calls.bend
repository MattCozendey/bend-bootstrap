import Base
import ../../Book/impl.bend as Bk
import ../Flow/impl.bend as Fl
import ../Flow/spec.bend as Fs
import ./impl.bend as Nt

type Call is Data:
  Call{f: Nt.Fn, xs: Fl.Val}

def Call.thunk(c: Call) -> Fl.Val:
  match c:
    case Call{f, xs}:
      Fl.Val.exp{f, xs}

type Fork is Data:
  Fork{q: Bk.Quan, a: Call, b: Call}

def Fork.of(v: Fl.Val) -> Maybe<&2, Fork>:
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}}:
      Some{Fork{Bk.Quan.Q1{}, Call{f, xs}, Call{g, ys}}}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}}:
      Some{Fork{Bk.Quan.Q2{}, Call{f, xs}, Call{g, ys}}}
    case _:
      None{}

def Returns(+p: Fs.Prog, +c: Call, +v: Fl.Val) -> Type:
  {Fl.Val.is_term(v) == True{} : Bool} &
    (@+fs: List<&2, Fl.Frame> ->
      Sigma<Nat, n => {Fl.State.run(n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(c), fs)) ==
        Fl.Step.ret(Fs.Prog.blocks(p), v, fs) : Fl.Step}>)

def Fork.left(q: Bk.Quan, b: Call, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  Con{Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{Call.thunk(b), Fl.Val.nil{}}}, fs}

def Fork.right(q: Bk.Quan, x: Fl.Val, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{x, Fl.Val.nil{}}}, fs}

# LAW: both calls are needed and their results rejoin on the original continuation.
law a_fork_needs_both_calls:
  for +p: Fs.Prog
  for +v: Fl.Val
  for +q: Bk.Quan
  for +a: Call
  for +b: Call
  for split: {Fork.of(v) == Some{Fork{q, a, b}} : Maybe<&2, Fork>}
  for +fs: List<&2, Fl.Frame>
  for +x: Fl.Val
  for +y: Fl.Val
  Sigma<Nat, n => {Fl.State.run(n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
    Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(a), Fork.left(q, b, fs)) : Fl.Step}> &
    Sigma<Nat, m => {Fl.State.run(m, Fs.Prog.blocks(p), Fl.Step.ret(Fs.Prog.blocks(p), x, Fork.left(q, b, fs))) ==
      Fl.Step.eval(Fs.Prog.blocks(p), Call.thunk(b), Fork.right(q, x, fs)) : Fl.Step}> &
    (Returns(p, a, x) -> Returns(p, b, y) ->
      Sigma<Nat, k => {Fl.State.run(k, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
        Fl.Step.ret(Fs.Prog.blocks(p), Fl.Val.tup{q, x, y}, fs) : Fl.Step}>)
