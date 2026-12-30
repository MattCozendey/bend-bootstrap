import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/run_flow.bend as Rf
import ../calls.bend as Nc

def Reaches(+bs: List<&2, Fl.Block>, s: Fl.Step, t: Fl.Step) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step}>

def chain(+bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, st: Reaches(bs, s, t), tu: Reaches(bs, t, u)) ->
  Reaches(bs, s, u):
  (+i, e) = st
  (+j, g) = tu
  (Nat.add(i, j), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, j), bs, s), Fl.State.run(j, bs, Fl.State.run(i, bs, s)), u,
    Rf.run.add(i, j, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(i, bs, s), t, e) : {Fl.State.run(j, bs, _) == u : Fl.Step}; g)))

def Pair.state(q: Bk.Quan, x: Fl.Val, y: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}},
    Fl.Val.con{y, Fl.Val.con{x, Fl.Val.nil{}}}, fs}

def joined(+bs: List<&2, Fl.Block>, +q: Bk.Quan, +x: Fl.Val, +y: Fl.Val, +fs: List<&2, Fl.Frame>,
  xt: {Fl.Val.is_term(x) == True{} : Bool}, yt: {Fl.Val.is_term(y) == True{} : Bool}) ->
  {Fl.State.run(2n, bs, Fl.Step.next{Pair.state(q, x, y, fs)}) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, fs) : Fl.Step}:
  match fs:
    case Nil{}:
      %Equal.sym(Bool, Bool.and(Fl.Val.is_term(x), Fl.Val.is_term(y)), True{}, K.and.i(Fl.Val.is_term(x), Fl.Val.is_term(y), xt, yt)) :
        {Fl.State.run(1n, bs, Fl.State.step.if(_, bs, Pair.state(q, x, y, Nil{}))) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, Nil{}) : Fl.Step}
      {==}
    case Con{+head, +tail}:
      %Equal.sym(Bool, Bool.and(Fl.Val.is_term(x), Fl.Val.is_term(y)), True{}, K.and.i(Fl.Val.is_term(x), Fl.Val.is_term(y), xt, yt)) :
        {Fl.State.run(1n, bs, Fl.State.step.if(_, bs, Pair.state(q, x, y, Con{head, tail}))) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, Con{head, tail}) : Fl.Step}
      {==}

def Steps(+p: Fs.Prog, v: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +y: Fl.Val, split: Maybe<&2, Nc.Fork>) -> Type:
  match split:
    case None{}:
      Unit
    case Some{Nc.Fork{+q, a, +b}}:
      {Fl.State.run(1n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
        Fl.Step.eval(Fs.Prog.blocks(p), Nc.Call.thunk(a), Nc.Fork.left(q, b, fs)) : Fl.Step} &
      {Fl.State.run(2n, Fs.Prog.blocks(p), Fl.Step.ret(Fs.Prog.blocks(p), x, Nc.Fork.left(q, b, fs))) ==
        Fl.Step.eval(Fs.Prog.blocks(p), Nc.Call.thunk(b), Nc.Fork.right(q, x, fs)) : Fl.Step} &
      ({Fl.Val.is_term(x) == True{} : Bool} -> {Fl.Val.is_term(y) == True{} : Bool} ->
        {Fl.State.run(2n, Fs.Prog.blocks(p), Fl.Step.ret(Fs.Prog.blocks(p), y, Nc.Fork.right(q, x, fs))) ==
          Fl.Step.ret(Fs.Prog.blocks(p), Fl.Val.tup{q, x, y}, fs) : Fl.Step})

def steps(+p: Fs.Prog, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +y: Fl.Val) ->
  Steps(p, v, fs, x, y, Nc.Fork.of(v)):
  match p v:
    case Fs.Prog{st, ps} Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.exp{_, _}}:
      ({==}, ({==}, xt => yt => joined(Fs.Prog.blocks(Fs.Prog{st, ps}), Bk.Quan.Q1{}, x, y, fs, xt, yt)))
    case Fs.Prog{st, ps} Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.exp{_, _}}:
      ({==}, ({==}, xt => yt => joined(Fs.Prog.blocks(Fs.Prog{st, ps}), Bk.Quan.Q2{}, x, y, fs, xt, yt)))
    case _ Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.lab{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.rfl{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.opq{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.ctor{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.nat{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.u32{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.word{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.odd{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.fun{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.nil{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.con{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{_, _, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, Fl.Val.tup{_, _, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.lab{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.rfl{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.opq{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.ctor{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.nat{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.u32{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.word{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{_}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.odd{_}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.fun{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.nil{}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{_, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.con{_, _}}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{_, _, _}, _}:
      Unit{}
    case _ Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, Fl.Val.tup{_, _, _}}:
      Unit{}
    case _ Fl.Val.lab{_}:
      Unit{}
    case _ Fl.Val.rfl{}:
      Unit{}
    case _ Fl.Val.opq{}:
      Unit{}
    case _ Fl.Val.ctor{_, _}:
      Unit{}
    case _ Fl.Val.nat{_}:
      Unit{}
    case _ Fl.Val.u32{_}:
      Unit{}
    case _ Fl.Val.word{_, _}:
      Unit{}
    case _ Fl.Val.odd{_}:
      Unit{}
    case _ Fl.Val.fun{_, _}:
      Unit{}
    case _ Fl.Val.exp{_, _}:
      Unit{}
    case _ Fl.Val.nil{}:
      Unit{}
    case _ Fl.Val.con{_, _}:
      Unit{}

def finish(+p: Fs.Prog, +v: Fl.Val, +q: Bk.Quan, +a: Nc.Call, +b: Nc.Call, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +y: Fl.Val,
  seq: Steps(p, v, fs, x, y, Some{Nc.Fork{q, a, b}}), ax: Nc.Returns(p, a, x), by: Nc.Returns(p, b, y)) ->
  Reaches(Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs), Fl.Step.ret(Fs.Prog.blocks(p), Fl.Val.tup{q, x, y}, fs)):
  (start, (right, end)) = seq
  (xt, left_steps) = ax
  (yt, right_steps) = by
  +bs = Fs.Prog.blocks(p)
  +left = Nc.Fork.left(q, b, fs)
  +next = Nc.Fork.right(q, x, fs)
  +i = Fl.Step.eval(bs, v, fs)
  +j = Fl.Step.eval(bs, Nc.Call.thunk(a), left)
  +k = Fl.Step.ret(bs, x, left)
  +m = Fl.Step.eval(bs, Nc.Call.thunk(b), next)
  +n = Fl.Step.ret(bs, y, next)
  +o = Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, fs)
  chain(bs, i, j, o, (1n, start),
    chain(bs, j, k, o, left_steps(left),
      chain(bs, k, m, o, (2n, right),
        chain(bs, m, n, o, right_steps(next), (2n, end(xt, yt))))))

def witness(+p: Fs.Prog, +v: Fl.Val, +q: Bk.Quan, +a: Nc.Call, +b: Nc.Call, +fs: List<&2, Fl.Frame>, +x: Fl.Val, +y: Fl.Val,
  seq: Steps(p, v, fs, x, y, Some{Nc.Fork{q, a, b}})) ->
  Sigma<Nat, n => {Fl.State.run(n, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
    Fl.Step.eval(Fs.Prog.blocks(p), Nc.Call.thunk(a), Nc.Fork.left(q, b, fs)) : Fl.Step}> &
    Sigma<Nat, m => {Fl.State.run(m, Fs.Prog.blocks(p), Fl.Step.ret(Fs.Prog.blocks(p), x, Nc.Fork.left(q, b, fs))) ==
      Fl.Step.eval(Fs.Prog.blocks(p), Nc.Call.thunk(b), Nc.Fork.right(q, x, fs)) : Fl.Step}> &
    (Nc.Returns(p, a, x) -> Nc.Returns(p, b, y) ->
      Sigma<Nat, k => {Fl.State.run(k, Fs.Prog.blocks(p), Fl.Step.eval(Fs.Prog.blocks(p), v, fs)) ==
        Fl.Step.ret(Fs.Prog.blocks(p), Fl.Val.tup{q, x, y}, fs) : Fl.Step}>):
  (+one, (+two, last)) = seq
  ((1n, one), ((2n, two), ax => by => finish(p, v, q, a, b, fs, x, y, (one, (two, last)), ax, by)))

def Nc.a_fork_needs_both_calls(p, v, q, a, b, split, fs, x, y):
  witness(p, v, q, a, b, fs, x, y, (%split : Steps(p, v, fs, x, y, _); steps(p, v, fs, x, y)))
