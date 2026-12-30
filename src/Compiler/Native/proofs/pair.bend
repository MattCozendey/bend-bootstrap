# A pair of two waiting calls is a fork
# =====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./walk.bend as Wa

# the frame that waits for the first call, and has the second one
def Left(q: Bk.Quan, b: Fl.Val) -> Fl.Frame:
  Fl.Frame{Fl.Rt.pair_a(q), A.One(b)}

# the frame that has the first value, and waits for the second one
def Right(q: Bk.Quan, x: Fl.Val) -> Fl.Frame:
  Fl.Frame{Fl.Rt.pair_b(q), A.One(x)}

# the second call, beside the first one
def Second(q: Bk.Quan, b: Fl.Val) -> Nc.Beside:
  Nc.Beside{Fl.Code.eval{Fl.Atom.loc{1n}}, Fl.Val.con{Fl.Val.opq{}, A.One(b)}, [0n], Right(q, Fl.Val.opq{}), [0n, 1n], Nil{}}

# the pair of the values x and y is made
def joined(+bs: List<&2, Fl.Block>, +q: Bk.Quan, +x: Fl.Val, +y: Fl.Val, fs: List<&2, Fl.Frame>, xt: A.T(Fl.Val.is_term(x)), yt: A.T(Fl.Val.is_term(y))) ->
  {Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}, Fl.Val.con{y, A.One(x)}, fs}}) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, fs) : Fl.Step}:
  match fs:
    case Nil{}:
      %Equal.sym(Bool, Bool.and(Fl.Val.is_term(x), Fl.Val.is_term(y)), True{}, K.and.i(Fl.Val.is_term(x), Fl.Val.is_term(y), xt, yt)) :
        {Fl.State.run(1n, bs, Fl.State.step.if(_, bs, Fl.State{Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}, Fl.Val.con{y, A.One(x)}, Nil{}})) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, Nil{}) : Fl.Step}
      {==}
    case Con{+g, +rest}:
      %Equal.sym(Bool, Bool.and(Fl.Val.is_term(x), Fl.Val.is_term(y)), True{}, K.and.i(Fl.Val.is_term(x), Fl.Val.is_term(y), xt, yt)) :
        {Fl.State.run(1n, bs, Fl.State.step.if(_, bs, Fl.State{Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}, Fl.Val.con{y, A.One(x)}, Con{g, rest}})) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, Con{g, rest}) : Fl.Step}
      {==}

# The pair of the calls a and b comes to a, under it the frame Left. Beside a is the call b: it starts b, whatever is
# in the hole. And with the values x and y of both the pair is made
def Forks(+bs: List<&2, Fl.Block>, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val) -> Type:
  (@+fs: List<&2, Fl.Frame> -> {Fl.State.run(1n, bs, Fl.Step.eval(bs, Fl.Val.tup{q, a, b}, fs)) == Fl.Step.eval(bs, a, Con{Left(q, b), fs}) : Fl.Step}) &
    (@+k: Nat -> {Nc.Frame.beside(1n+k, bs, [0n], Left(q, b), Fl.Val.opq{}) == Some{Second(q, b)} : Wa.MB()}) &
    (@+x: Fl.Val -> @+fs: List<&2, Fl.Frame> -> {Fl.State.run(1n, bs, Nc.Beside.start(Second(q, b), Fl.Val.con{x, A.One(b)}, fs)) == Fl.Step.eval(bs, b, fs) : Fl.Step}) &
    (@+x: Fl.Val -> @+y: Fl.Val -> A.T(Fl.Val.is_term(x)) -> A.T(Fl.Val.is_term(y)) -> @+fs: List<&2, Fl.Frame> ->
      {Fl.State.run(2n, bs, Fl.Step.ret(bs, y, Con{Right(q, x), fs})) == Fl.Step.ret(bs, Fl.Val.tup{q, x, y}, fs) : Fl.Step})

def forks(p: Fs.Prog, q: Bk.Quan, +f: Nt.Fn, +xs: Fl.Val, +g: Nt.Fn, +ys: Fl.Val, live: A.F(Cd.Quan.is_dead(q))) -> Forks(Fs.Prog.blocks(p), q, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}):
  match p q:
    case Fs.Prog{+st, +ps} Bk.Quan.Q0{}:
      K.ft(Forks(Fs.Prog.blocks(Fs.Prog{st, ps}), Bk.Quan.Q0{}, Fl.Val.exp{f, xs}, Fl.Val.exp{g, ys}), live)
    case Fs.Prog{+st, +ps} Bk.Quan.Q1{}:
      (+fs => {==}, (+k => {==}, (+x => +fs => {==}, +x => +y => xt => yt => +fs => joined(Fs.Prog.blocks(Fs.Prog{st, ps}), Bk.Quan.Q1{}, x, y, fs, xt, yt))))
    case Fs.Prog{+st, +ps} Bk.Quan.Q2{}:
      (+fs => {==}, (+k => {==}, (+x => +fs => {==}, +x => +y => xt => yt => +fs => joined(Fs.Prog.blocks(Fs.Prog{st, ps}), Bk.Quan.Q2{}, x, y, fs, xt, yt))))
