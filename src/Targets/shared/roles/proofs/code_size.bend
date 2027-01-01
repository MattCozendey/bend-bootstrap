# How many instructions a run can do inside a block
# =================================================
#
# Size: the instructions of a code, with those of all its ways. FACT inner: a step inside a block leaves a smaller code. FACT keeps: no step comes to a code that is
# larger than all blocks together. FACT quiet: so a run makes its next call, or it has ended, after few steps, whatever its values are.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/one.bend as Oc
import ../../../../Compiler/Native/proofs/waits.bend as Wt
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Bs() -> Data:
  List<&2, Fl.Block>

def Fs() -> Data:
  List<&2, Fl.Frame>

def Le(+a: Nat, +b: Nat) -> Data:
  A.T(Nat.is_le(a, b))

def Size(c: Fl.Code) -> Nat:
  match c:
    case Fl.Code.push{_, _, d}:
      1n+Size(d)
    case Fl.Code.op{_, b}:
      1n+Size(b)
    case Fl.Code.open{_, b}:
      1n+Size(b)
    case Fl.Code.split{_, _, d}:
      1n+Size(d)
    case Fl.Code.unpair{_, b}:
      1n+Size(b)
    case Fl.Code.pair{_, _, d}:
      1n+Size(d)
    case Fl.Code.data{_, b}:
      1n+Size(b)
    case Fl.Code.rfl{_, b}:
      1n+Size(b)
    case Fl.Code.norm{_, b}:
      1n+Size(b)
    case Fl.Code.mat{_, _, d, g}:
      1n+Nat.add(Size(d), Size(g))
    case Fl.Code.arm{_, _, _, g, h, m}:
      1n+Nat.add(Size(g), Nat.add(Size(h), Size(m)))
    case Fl.Code.more{_, b, d}:
      1n+Nat.add(Size(b), Size(d))
    case Fl.Code.num{_, _, d, g}:
      1n+Nat.add(Size(d), Size(g))
    case Fl.Code.test{_, _, _, g, h}:
      1n+Nat.add(Size(g), Size(h))
    case Fl.Code.len{_, b, d}:
      1n+Nat.add(Size(b), Size(d))
    case Fl.Code.at{_, _, _, g, h}:
      1n+Nat.add(Size(g), Size(h))
    case Fl.Code.put{_, _, _, _, h, m}:
      1n+Nat.add(Size(h), Size(m))
    case _:
      0n

# those of all blocks together
def Blocks.size(bs: Bs()) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Fl.Block{_, _, _, c}, rest}:
      Nat.add(Size(c), Blocks.size(rest))

# the code of s is smaller than m
def Under(s: Fl.Step, +m: Nat) -> Data:
  match s:
    case Fl.Step.next{Fl.State{+c, _, _}}:
      Le(1n+Size(c), m)
    case _:
      Unit

# it has at most m
def Fits(s: Fl.Step, +m: Nat) -> Data:
  match s:
    case Fl.Step.next{Fl.State{+c, _, _}}:
      Le(Size(c), m)
    case _:
      Unit

def le.up(a: Nat) -> Le(a, 1n+a):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      le.up(p)

def le.right(a: Nat, +b: Nat) -> Le(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n+(+p):
      K.le.trans(b, Nat.add(p, b), 1n+Nat.add(p, b), le.right(p, b), le.up(Nat.add(p, b)))

# Inside a block
# --------------

def Kid.size(m: Maybe<&2, Ac.Kid>) -> Nat:
  match m:
    case Some{Ac.Kid{c, _}}:
      1n+Size(c)
    case None{}:
      0n

def kid.less(c: Fl.Code, i: Nat) -> Le(Kid.size(Ac.Kid.at(c, i)), Size(c)):
  match c i:
    case Fl.Code.op{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.op{+a, +b} 1n+_:
      {==}
    case Fl.Code.open{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.open{+a, +b} 1n+_:
      {==}
    case Fl.Code.split{+a, +b, +d} 0n:
      K.le.refl(Size(d))
    case Fl.Code.split{+a, +b, +d} 1n+_:
      {==}
    case Fl.Code.unpair{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.unpair{+a, +b} 1n+_:
      {==}
    case Fl.Code.pair{+a, +b, +d} 0n:
      K.le.refl(Size(d))
    case Fl.Code.pair{+a, +b, +d} 1n+_:
      {==}
    case Fl.Code.data{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.data{+a, +b} 1n+_:
      {==}
    case Fl.Code.rfl{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.rfl{+a, +b} 1n+_:
      {==}
    case Fl.Code.norm{+a, +b} 0n:
      K.le.refl(Size(b))
    case Fl.Code.norm{+a, +b} 1n+_:
      {==}
    case Fl.Code.mat{+a, +b, +d, +g} 0n:
      K.le.add(Size(d), Size(g))
    case Fl.Code.mat{+a, +b, +d, +g} 1n:
      le.right(Size(d), Size(g))
    case Fl.Code.mat{+a, +b, +d, +g} 2n+_:
      {==}
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m} 0n:
      K.le.add(Size(g), Nat.add(Size(h), Size(m)))
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m} 1n:
      K.le.trans(Size(h), Nat.add(Size(h), Size(m)), Nat.add(Size(g), Nat.add(Size(h), Size(m))), K.le.add(Size(h), Size(m)), le.right(Size(g), Nat.add(Size(h), Size(m))))
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m} 2n:
      K.le.trans(Size(m), Nat.add(Size(h), Size(m)), Nat.add(Size(g), Nat.add(Size(h), Size(m))), le.right(Size(h), Size(m)), le.right(Size(g), Nat.add(Size(h), Size(m))))
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m} 3n+_:
      {==}
    case Fl.Code.more{+a, +b, +d} 0n:
      K.le.add(Size(b), Size(d))
    case Fl.Code.more{+a, +b, +d} 1n:
      le.right(Size(b), Size(d))
    case Fl.Code.more{+a, +b, +d} 2n+_:
      {==}
    case Fl.Code.num{+a, +b, +d, +g} 0n:
      K.le.add(Size(d), Size(g))
    case Fl.Code.num{+a, +b, +d, +g} 1n:
      le.right(Size(d), Size(g))
    case Fl.Code.num{+a, +b, +d, +g} 2n+_:
      {==}
    case Fl.Code.test{+a, +b, +d, +g, +h} 0n:
      K.le.add(Size(g), Size(h))
    case Fl.Code.test{+a, +b, +d, +g, +h} 1n:
      le.right(Size(g), Size(h))
    case Fl.Code.test{+a, +b, +d, +g, +h} 2n+_:
      {==}
    case Fl.Code.len{+a, +b, +d} 0n:
      K.le.add(Size(b), Size(d))
    case Fl.Code.len{+a, +b, +d} 1n:
      le.right(Size(b), Size(d))
    case Fl.Code.len{+a, +b, +d} 2n+_:
      {==}
    case Fl.Code.at{+a, +b, +d, +g, +h} 0n:
      K.le.add(Size(g), Size(h))
    case Fl.Code.at{+a, +b, +d, +g, +h} 1n:
      le.right(Size(g), Size(h))
    case Fl.Code.at{+a, +b, +d, +g, +h} 2n+_:
      {==}
    case Fl.Code.put{+a, +b, +d, +g, +h, +m} 0n:
      K.le.add(Size(h), Size(m))
    case Fl.Code.put{+a, +b, +d, +g, +h, +m} 1n:
      le.right(Size(h), Size(m))
    case Fl.Code.put{+a, +b, +d, +g, +h, +m} 2n+_:
      {==}
    case Fl.Code.push{_, _, _} _:
      {==}
    case Fl.Code.ret{_} _:
      {==}
    case Fl.Code.eval{_} _:
      {==}
    case Fl.Code.app{_, _, _} _:
      {==}
    case Fl.Code.apply{_, _, _} _:
      {==}
    case Fl.Code.jump{_, _} _:
      {==}
    case Fl.Code.min{_, _} _:
      {==}
    case Fl.Code.stuck{} _:
      {==}

def kid.under(+c: Fl.Code, +d: Fl.Code, +n: Nat, h: A.Ex(Nat, i => {Ac.Kid.at(c, i) == Some{Ac.Kid{d, n}} : Maybe<&2, Ac.Kid>})) -> Le(1n+Size(d), Size(c)):
  (+i, e) = h
  %e : Le(Kid.size(_), Size(c))
  kid.less(c, i)

def act.under(o: Ac.Act, +c: Fl.Code, +e: Fl.Val, +fs: Fs(), h: Ac.Act.ok(o, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0))) -> Under(Ac.Act.step(o, e, fs), Size(c)):
  match o:
    case Ac.Act.stay{+d}:
      kid.under(c, d, 0n, h)
    case Ac.Act.bind{+d, +vs}:
      kid.under(c, d, Fl.Val.length(vs), h)
    case Ac.Act.stuck{}:
      Unit{}
    case Ac.Act.wrong{}:
      Unit{}

def instr.under(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), i: Ac.Instr(bs, c, Nil{}, e, c0 => k0 => Ac.Good(Ac.Want.kid{c}, c0, k0))) -> Under(Fl.State.step(bs, Fl.State{c, e, fs}), Size(c)):
  (+o, (h, g)) = i
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), Ac.Act.step(o, e, fs), g(e, A.same.refl(Nil{}, e), fs)) : Under(_, Size(c))
  act.under(o, c, e, fs, h)

def push.under(m: A.MV(), +f: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Under(Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}), 1n+Size(d)):
  match m:
    case Some{_}:
      K.le.refl(Size(d))
    case None{}:
      Unit{}

def first(-X: Data, -Y: Data, h: K.P2(X, Y)) -> X:
  (x, _) = h
  x

# the code goes on inside its block
def Is.inner(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.ret{_}:
      False{}
    case Fl.Code.eval{_}:
      False{}
    case Fl.Code.app{_, _, _}:
      False{}
    case Fl.Code.apply{_, _, _}:
      False{}
    case Fl.Code.jump{_, _}:
      False{}
    case Fl.Code.min{_, _}:
      False{}
    case Fl.Code.stuck{}:
      False{}
    case _:
      True{}

# FACT: a step inside a block leaves a smaller code
def inner(c: Fl.Code, +bs: Bs(), +e: Fl.Val, +fs: Fs(), i: A.T(Is.inner(c))) -> Under(Fl.State.step(bs, Fl.State{c, e, fs}), Size(c)):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      push.under(Fl.Atom.vals(e, as), f, d, e, fs)
    case Fl.Code.op{+a, +b}:
      instr.under(bs, Fl.Code.op{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.op{a, b}}, Fl.Code.op{a, b}, first(A.T(Ac.Head(Fl.Code.op{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.op{a, b})), Wt.nexts.kid(Fl.Code.op{a, b})))
    case Fl.Code.open{+a, +b}:
      instr.under(bs, Fl.Code.open{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.open{a, b}}, Fl.Code.open{a, b}, first(A.T(Ac.Head(Fl.Code.open{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.open{a, b})), Wt.nexts.kid(Fl.Code.open{a, b})))
    case Fl.Code.split{+a, +b, +d}:
      instr.under(bs, Fl.Code.split{a, b, d}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.split{a, b, d}}, Fl.Code.split{a, b, d}, first(A.T(Ac.Head(Fl.Code.split{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.split{a, b, d})), Wt.nexts.kid(Fl.Code.split{a, b, d})))
    case Fl.Code.unpair{+a, +b}:
      instr.under(bs, Fl.Code.unpair{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.unpair{a, b}}, Fl.Code.unpair{a, b}, first(A.T(Ac.Head(Fl.Code.unpair{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.unpair{a, b})), Wt.nexts.kid(Fl.Code.unpair{a, b})))
    case Fl.Code.pair{+a, +b, +d}:
      instr.under(bs, Fl.Code.pair{a, b, d}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.pair{a, b, d}}, Fl.Code.pair{a, b, d}, first(A.T(Ac.Head(Fl.Code.pair{a, b, d}, Nil{})), Ac.Sees(d, Nil{}), Oc.sees.nil(Fl.Code.pair{a, b, d})), Wt.nexts.kid(Fl.Code.pair{a, b, d})))
    case Fl.Code.data{+a, +b}:
      instr.under(bs, Fl.Code.data{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.data{a, b}}, Fl.Code.data{a, b}, first(A.T(Ac.Head(Fl.Code.data{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.data{a, b})), Wt.nexts.kid(Fl.Code.data{a, b})))
    case Fl.Code.rfl{+a, +b}:
      instr.under(bs, Fl.Code.rfl{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.rfl{a, b}}, Fl.Code.rfl{a, b}, first(A.T(Ac.Head(Fl.Code.rfl{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.rfl{a, b})), Wt.nexts.kid(Fl.Code.rfl{a, b})))
    case Fl.Code.norm{+a, +b}:
      instr.under(bs, Fl.Code.norm{a, b}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.norm{a, b}}, Fl.Code.norm{a, b}, first(A.T(Ac.Head(Fl.Code.norm{a, b}, Nil{})), Ac.Sees(b, Nil{}), Oc.sees.nil(Fl.Code.norm{a, b})), Wt.nexts.kid(Fl.Code.norm{a, b})))
    case Fl.Code.mat{+a, +b, +d, +g}:
      instr.under(bs, Fl.Code.mat{a, b, d, g}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.mat{a, b, d, g}}, Fl.Code.mat{a, b, d, g}, first(A.T(Ac.Head(Fl.Code.mat{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.mat{a, b, d, g})), Wt.nexts.kid(Fl.Code.mat{a, b, d, g})))
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m}:
      instr.under(bs, Fl.Code.arm{a, b, d, g, h, m}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.arm{a, b, d, g, h, m}}, Fl.Code.arm{a, b, d, g, h, m}, first(A.T(Ac.Head(Fl.Code.arm{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(g, Nil{}), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{}))), Oc.sees.nil(Fl.Code.arm{a, b, d, g, h, m})), Wt.nexts.kid(Fl.Code.arm{a, b, d, g, h, m})))
    case Fl.Code.more{+a, +b, +d}:
      instr.under(bs, Fl.Code.more{a, b, d}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.more{a, b, d}}, Fl.Code.more{a, b, d}, first(A.T(Ac.Head(Fl.Code.more{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.more{a, b, d})), Wt.nexts.kid(Fl.Code.more{a, b, d})))
    case Fl.Code.num{+a, +b, +d, +g}:
      instr.under(bs, Fl.Code.num{a, b, d, g}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.num{a, b, d, g}}, Fl.Code.num{a, b, d, g}, first(A.T(Ac.Head(Fl.Code.num{a, b, d, g}, Nil{})), K.P2(Ac.Sees(d, Nil{}), Ac.Sees(g, Nil{})), Oc.sees.nil(Fl.Code.num{a, b, d, g})), Wt.nexts.kid(Fl.Code.num{a, b, d, g})))
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      instr.under(bs, Fl.Code.test{a, b, d, g, h}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.test{a, b, d, g, h}}, Fl.Code.test{a, b, d, g, h}, first(A.T(Ac.Head(Fl.Code.test{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.test{a, b, d, g, h})), Wt.nexts.kid(Fl.Code.test{a, b, d, g, h})))
    case Fl.Code.len{+a, +b, +d}:
      instr.under(bs, Fl.Code.len{a, b, d}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.len{a, b, d}}, Fl.Code.len{a, b, d}, first(A.T(Ac.Head(Fl.Code.len{a, b, d}, Nil{})), K.P2(Ac.Sees(b, Nil{}), Ac.Sees(d, Nil{})), Oc.sees.nil(Fl.Code.len{a, b, d})), Wt.nexts.kid(Fl.Code.len{a, b, d})))
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      instr.under(bs, Fl.Code.at{a, b, d, g, h}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.at{a, b, d, g, h}}, Fl.Code.at{a, b, d, g, h}, first(A.T(Ac.Head(Fl.Code.at{a, b, d, g, h}, Nil{})), K.P2(Ac.Sees(g, Nil{}), Ac.Sees(h, Nil{})), Oc.sees.nil(Fl.Code.at{a, b, d, g, h})), Wt.nexts.kid(Fl.Code.at{a, b, d, g, h})))
    case Fl.Code.put{+a, +b, +d, +g, +h, +m}:
      instr.under(bs, Fl.Code.put{a, b, d, g, h, m}, e, fs, Ac.inner(bs, Nil{}, e, Ac.Want.kid{Fl.Code.put{a, b, d, g, h, m}}, Fl.Code.put{a, b, d, g, h, m}, first(A.T(Ac.Head(Fl.Code.put{a, b, d, g, h, m}, Nil{})), K.P2(Ac.Sees(h, Nil{}), Ac.Sees(m, Nil{})), Oc.sees.nil(Fl.Code.put{a, b, d, g, h, m})), Wt.nexts.kid(Fl.Code.put{a, b, d, g, h, m})))
    case Fl.Code.ret{+a}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, fs}), 0n), i)
    case Fl.Code.eval{+a}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, fs}), 0n), i)
    case Fl.Code.app{+a, +b, +d}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.app{a, b, d}, e, fs}), 0n), i)
    case Fl.Code.apply{+a, +b, +d}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.apply{a, b, d}, e, fs}), 0n), i)
    case Fl.Code.jump{+a, +b}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.jump{a, b}, e, fs}), 0n), i)
    case Fl.Code.min{+a, +b}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, fs}), 0n), i)
    case Fl.Code.stuck{}:
      K.ff(Under(Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, fs}), 0n), i)

# At the end of a block
# ---------------------

def MC() -> Data:
  Maybe<&2, Ss.Call>

# where the code makes no call, its step has no next state
def Halts(m: MC(), +s: Fl.Step) -> Data:
  match m:
    case Some{_}:
      Unit
    case None{}:
      {Rf.is_next(s) == False{} : Bool}

def map.halts(m: A.MV(), -k: Fl.Val -> Fl.Step, -h: Fl.Val -> Ss.Call) -> Halts(Maybe.map(&2, Fl.Val, Ss.Call, h, m), Fl.Step.with(m, k)):
  match m:
    case Some{_}:
      Unit{}
    case None{}:
      {==}

def two.halts(m: A.MV(), n: A.MV(), -k: Fl.Val -> Fl.Val -> Fl.Step, -h: Fl.Val -> Fl.Val -> MC(), e: @+v: Fl.Val -> @+w: Fl.Val -> Halts(h(v, w), k(v, w))) ->
  Halts(Maybe.bind(&2, Fl.Val, Ss.Call, m, v => Maybe.bind(&2, Fl.Val, Ss.Call, n, w => h(v, w))), Fl.Step.with2(m, n, k)):
  match m n:
    case Some{+v} Some{+w}:
      e(v, w)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def apply.halts(m: A.MV(), n: A.MV(), +bs: Bs(), +d: Bool, +fs: Fs()) ->
  Halts(Maybe.bind(&2, Fl.Val, Ss.Call, m, v => Maybe.map(&2, Fl.Val, Ss.Call, w => Ss.Call.apply{d, v, w, fs}, n)), Fl.Step.with2(m, n, v => w => Fl.Step.apply(bs, d, v, w, fs))):
  match m n:
    case Some{_} Some{_}:
      Unit{}
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def app.halts(f: Fl.Val, +d: Bool, +x: Fl.Val, +bs: Bs(), +fs: Fs()) -> Halts(Ss.App.call(d, f, x, fs), Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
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

def meet.halts(m: Maybe<Bk.Term>, +bs: Bs(), +fs: Fs()) -> Halts(Ss.Min.call(Fl.Step.min.of(m, Nil{}, Nil{}), fs), Fl.Step.min.of(m, bs, fs)):
  match m:
    case Some{Bk.Term.Lab{_}}:
      Unit{}
    case Some{Bk.Term.Var{_}}:
      {==}
    case Some{Bk.Term.Ref{_}}:
      {==}
    case Some{Bk.Term.Ann{_, _}}:
      {==}
    case Some{Bk.Term.Let{_, _, _}}:
      {==}
    case Some{Bk.Term.Typ{_}}:
      {==}
    case Some{Bk.Term.Min{_, _}}:
      {==}
    case Some{Bk.Term.All{_, _, _}}:
      {==}
    case Some{Bk.Term.Lam{_, _}}:
      {==}
    case Some{Bk.Term.App{_, _, _}}:
      {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case Some{Bk.Term.Prj{_}}:
      {==}
    case Some{Bk.Term.Enu{_}}:
      {==}
    case Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case Some{Bk.Term.Efq{}}:
      {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case Some{Bk.Term.Rfl{}}:
      {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      {==}
    case None{}:
      {==}

def min.lab.halts(w: Fl.Val, +i: List<&2, Word(8n)>, +bs: Bs(), +fs: Fs()) -> Halts(Ss.Min.call(Fl.Step.min(Fl.Val.lab{i}, w, Nil{}, Nil{}), fs), Fl.Step.min(Fl.Val.lab{i}, w, bs, fs)):
  match w:
    case Fl.Val.lab{+j}:
      meet.halts(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs)
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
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

def min.halts(v: Fl.Val, +w: Fl.Val, +bs: Bs(), +fs: Fs()) -> Halts(Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), fs), Fl.Step.min(v, w, bs, fs)):
  match v:
    case Fl.Val.lab{+i}:
      min.lab.halts(w, i, bs, fs)
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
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

# a state that is not fine has no next state
def fine.halts(b: Bool, m: MC(), +bs: Bs(), +u: Fl.State, h: Halts(m, Fl.State.step.of(bs, u))) -> Halts(m, Fl.State.step.if(b, bs, u)):
  match b m:
    case True{} None{}:
      h
    case True{} Some{_}:
      Unit{}
    case False{} None{}:
      {==}
    case False{} Some{_}:
      Unit{}

def tail.halts(c: Fl.Code, +bs: Bs(), +e: Fl.Val, +fs: Fs(), +i: {Is.inner(c) == False{} : Bool}) -> Halts(Ss.Tail.call(Fl.State{c, e, fs}), Fl.State.step.of(bs, Fl.State{c, e, fs})):
  match c:
    case Fl.Code.ret{+a}:
      map.halts(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, fs), v => Ss.Give.call(v, fs))
    case Fl.Code.eval{+a}:
      map.halts(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, fs), +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs))
    case Fl.Code.app{+d, +a, +b}:
      two.halts(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => Fl.Step.app(bs, d, v, w, fs), v => w => Ss.App.call(d, v, w, fs), +v => +w => app.halts(v, d, w, bs, fs))
    case Fl.Code.apply{+d, +a, +b}:
      apply.halts(Fl.Atom.val(e, a), Fl.Atom.val(e, b), bs, d, fs)
    case Fl.Code.jump{+g, +as}:
      map.halts(Fl.Atom.vals(e, as), v => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, v, fs), v => Ss.Call.block{g, Fl.Way.run{}, v, fs})
    case Fl.Code.min{+a, +b}:
      two.halts(Fl.Atom.val(e, a), Fl.Atom.val(e, b), v => w => Fl.Step.min(v, w, bs, fs), v => w => Ss.Min.call(Fl.Step.min(v, w, Nil{}, Nil{}), fs), +v => +w => min.halts(v, w, bs, fs))
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.op{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.op{a, b}, e, fs})), i)
    case Fl.Code.open{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.open{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.open{a, b}, e, fs})), i)
    case Fl.Code.split{+a, +b, +d}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.split{a, b, d}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.split{a, b, d}, e, fs})), i)
    case Fl.Code.unpair{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.unpair{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.unpair{a, b}, e, fs})), i)
    case Fl.Code.pair{+a, +b, +d}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.pair{a, b, d}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.pair{a, b, d}, e, fs})), i)
    case Fl.Code.data{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.data{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.data{a, b}, e, fs})), i)
    case Fl.Code.rfl{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.rfl{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.rfl{a, b}, e, fs})), i)
    case Fl.Code.norm{+a, +b}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.norm{a, b}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.norm{a, b}, e, fs})), i)
    case Fl.Code.mat{+a, +b, +d, +g}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.mat{a, b, d, g}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.mat{a, b, d, g}, e, fs})), i)
    case Fl.Code.arm{+a, +b, +d, +g, +h, +m}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.arm{a, b, d, g, h, m}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.arm{a, b, d, g, h, m}, e, fs})), i)
    case Fl.Code.more{+a, +b, +d}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.more{a, b, d}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.more{a, b, d}, e, fs})), i)
    case Fl.Code.num{+a, +b, +d, +g}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.num{a, b, d, g}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.num{a, b, d, g}, e, fs})), i)
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.test{a, b, d, g, h}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.test{a, b, d, g, h}, e, fs})), i)
    case Fl.Code.len{+a, +b, +d}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.len{a, b, d}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.len{a, b, d}, e, fs})), i)
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.at{a, b, d, g, h}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.at{a, b, d, g, h}, e, fs})), i)
    case Fl.Code.put{+a, +b, +d, +g, +h, +m}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.put{a, b, d, g, h, m}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.put{a, b, d, g, h, m}, e, fs})), i)
    case Fl.Code.push{+a, +b, +d}:
      K.ft(Halts(Ss.Tail.call(Fl.State{Fl.Code.push{a, b, d}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.push{a, b, d}, e, fs})), i)

def halts(+bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), i: {Is.inner(c) == False{} : Bool}) -> Halts(Ss.Tail.call(Fl.State{c, e, fs}), Fl.State.step(bs, Fl.State{c, e, fs})):
  fine.halts(Fl.State.is_fine(Fl.State{c, e, fs}), Ss.Tail.call(Fl.State{c, e, fs}), bs, Fl.State{c, e, fs}, tail.halts(c, bs, e, fs, i))

# A run stays below the largest code
# ----------------------------------

def Block.size(b: Maybe<&2, Fl.Block>) -> Nat:
  match b:
    case Some{Fl.Block{_, _, _, c}}:
      Size(c)
    case None{}:
      0n

def find.if(b: Bool, +c: Fl.Code, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +rest: Bs(), +g: Nt.Fn, h: Le(Block.size(Fl.Block.find(rest, g)), Blocks.size(rest))) ->
  Le(Block.size(Fl.Block.find.if(b, Fl.Block{f, w, n, c}, u => Fl.Block.find(rest, g))), Nat.add(Size(c), Blocks.size(rest))):
  match b:
    case True{}:
      K.le.add(Size(c), Blocks.size(rest))
    case False{}:
      K.le.trans(Block.size(Fl.Block.find(rest, g)), Blocks.size(rest), Nat.add(Size(c), Blocks.size(rest)), h, le.right(Size(c), Blocks.size(rest)))

def find.fits(bs: Bs(), +g: Nt.Fn) -> Le(Block.size(Fl.Block.find(bs, g)), Blocks.size(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      find.if(Nt.Fn.is_eq(f, g), c, f, w, n, rest, g, find.fits(rest, g))

# m is as much as all blocks have
def Whole(+bs: Bs(), +m: Nat) -> Data:
  Le(Blocks.size(bs), m)

def found(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +f: Nt.Fn) -> Le(Block.size(Fl.Block.find(bs, f)), m):
  K.le.trans(Block.size(Fl.Block.find(bs, f)), Blocks.size(bs), m, find.fits(bs, f), w)

def start.fits(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fs(), +m: Nat, h: Le(Size(c), m)) -> Fits(Fl.Step.start(ok, c, vs, fs), m):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def enter.fits(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: Fs(), +m: Nat, h: Le(Block.size(b), m)) -> Fits(Fl.Step.enter(b, w, vs, fs), m):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.fits(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, m, h)
    case None{}:
      Unit{}

def app.if.fits(same: Bool, +ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fs(), +m: Nat, h: Le(Size(c), m)) -> Fits(Fl.Step.app.if(same, ok, c, vs, fs), m):
  match same:
    case True{}:
      start.fits(ok, c, vs, fs, m, h)
    case False{}:
      Unit{}

def app.enter.fits(b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +fs: Fs(), +m: Nat, h: Le(Block.size(b), m)) -> Fits(Fl.Step.app.enter(b, d, vs, fs), m):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      app.if.fits(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, m, h)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def ret.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +v: Fl.Val, fs: Fs()) -> Fits(Fl.Step.ret(bs, v, fs), m):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter.fits(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, m, found(bs, m, w, f))

def eval.pair.fits(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Fs(), +m: Nat) -> Fits(Fl.Step.eval.pair(dead, q, a, b, fs), m):
  match dead:
    case True{}:
      K.le.of_zero(m)
    case False{}:
      K.le.of_zero(m)

def eval.two.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.eval.two(bs, t, v, fs), m):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair.fits(Cd.Quan.is_dead(q), q, a, b, fs, m)
    case None{}:
      ret.fits(bs, m, w, v, fs)

def eval.fits(data: Bool, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +v: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.eval.if(data, bs, v, fs), m):
  match data v:
    case True{} v0:
      ret.fits(bs, m, w, v0, fs)
    case False{} Fl.Val.exp{+f, +vs}:
      enter.fits(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, m, found(bs, m, w, f))
    case False{} Fl.Val.nil{}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs)
    case False{} Fl.Val.con{+a, +b}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.con{a, b}), Fl.Val.con{a, b}, fs)
    case False{} Fl.Val.fun{+a, +b}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.fun{a, b}), Fl.Val.fun{a, b}, fs)
    case False{} Fl.Val.lab{+a}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.lab{a}), Fl.Val.lab{a}, fs)
    case False{} Fl.Val.rfl{}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs)
    case False{} Fl.Val.opq{}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs)
    case False{} Fl.Val.tup{+a, +b, +c}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.tup{a, b, c}), Fl.Val.tup{a, b, c}, fs)
    case False{} Fl.Val.ctor{+a, +b}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.ctor{a, b}), Fl.Val.ctor{a, b}, fs)
    case False{} Fl.Val.nat{+a}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.nat{a}), Fl.Val.nat{a}, fs)
    case False{} Fl.Val.u32{+a}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.u32{a}), Fl.Val.u32{a}, fs)
    case False{} Fl.Val.word{+a, +b}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.word{a, b}), Fl.Val.word{a, b}, fs)
    case False{} Fl.Val.odd{+a}:
      eval.two.fits(bs, m, w, Fl.Val.two(Fl.Val.odd{a}), Fl.Val.odd{a}, fs)

def app.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +d: Bool, f: Fl.Val, +x: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.app(bs, d, f, x, fs), m):
  match f:
    case Fl.Val.fun{+h, +vs}:
      app.enter.fits(Fl.Block.find(bs, h), d, Fl.Val.con{x, vs}, fs, m, found(bs, m, w, h))
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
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

def apply.if.fits(dead: Bool, t: Bool, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +f: Fl.Val, +x: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.apply.if(dead, t, bs, f, x, fs), m):
  match dead t:
    case True{} True{}:
      app.fits(bs, m, w, True{}, f, x, fs)
    case True{} False{}:
      app.fits(bs, m, w, True{}, f, x, fs)
    case False{} False{}:
      app.fits(bs, m, w, False{}, f, x, fs)
    case False{} True{}:
      K.le.of_zero(m)

def apply.lab.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, y: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.apply(bs, t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs), m):
  match y:
    case Fl.Val.con{+x, +rest}:
      apply.if.fits(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, m, w, f, x, Fl.Step.apply.rest(t, rest, fs))
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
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

def apply.con.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +t: Bool, +f: Fl.Val, a: Fl.Val, +y: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.apply(bs, t, f, Fl.Val.con{a, y}, fs), m):
  match a:
    case Fl.Val.lab{+q}:
      apply.lab.fits(bs, m, w, t, f, q, y, fs)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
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

def apply.fits(+bs: Bs(), +m: Nat, +w: Whole(bs, m), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: Fs()) -> Fits(Fl.Step.apply(bs, t, f, xs, fs), m):
  match xs:
    case Fl.Val.nil{}:
      ret.fits(bs, m, w, f, fs)
    case Fl.Val.con{+a, +y}:
      apply.con.fits(bs, m, w, t, f, a, y, fs)
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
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

def meet.fits(x: Maybe<Bk.Term>, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +fs: Fs()) -> Fits(Fl.Step.min.of(x, bs, fs), m):
  match x:
    case Some{Bk.Term.Lab{+k}}:
      ret.fits(bs, m, w, Fl.Val.lab{k}, fs)
    case Some{Bk.Term.Var{_}}:
      Unit{}
    case Some{Bk.Term.Ref{_}}:
      Unit{}
    case Some{Bk.Term.Ann{_, _}}:
      Unit{}
    case Some{Bk.Term.Let{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Typ{_}}:
      Unit{}
    case Some{Bk.Term.Min{_, _}}:
      Unit{}
    case Some{Bk.Term.All{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Lam{_, _}}:
      Unit{}
    case Some{Bk.Term.App{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Sig{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Tup{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Prj{_}}:
      Unit{}
    case Some{Bk.Term.Enu{_}}:
      Unit{}
    case Some{Bk.Term.Mat{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{_, _, _}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Unit{}
    case None{}:
      Unit{}

def min.lab.fits(+i: List<&2, Word(8n)>, b: Fl.Val, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +fs: Fs()) -> Fits(Fl.Step.min(Fl.Val.lab{i}, b, bs, fs), m):
  match b:
    case Fl.Val.lab{+j}:
      meet.fits(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, m, w, fs)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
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

def min.fits(a: Fl.Val, +b: Fl.Val, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +fs: Fs()) -> Fits(Fl.Step.min(a, b, bs, fs), m):
  match a:
    case Fl.Val.lab{+i}:
      min.lab.fits(i, b, bs, m, w, fs)
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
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

def with.fits(x: A.MV(), -k: Fl.Val -> Fl.Step, +m: Nat, h: @+v: Fl.Val -> Fits(k(v), m)) -> Fits(Fl.Step.with(x, k), m):
  match x:
    case Some{+v}:
      h(v)
    case None{}:
      Unit{}

def with2.fits(x: A.MV(), y: A.MV(), -k: Fl.Val -> Fl.Val -> Fl.Step, +m: Nat, h: @+v: Fl.Val -> @+u: Fl.Val -> Fits(k(v)(u), m)) -> Fits(Fl.Step.with2(x, y, k), m):
  match x y:
    case Some{+v} Some{+u}:
      h(v, u)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def fine.fits(b: Bool, +bs: Bs(), +u: Fl.State, +m: Nat, h: Fits(Fl.State.step.of(bs, u), m)) -> Fits(Fl.State.step.if(b, bs, u), m):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def leaver.fits(c: Fl.Code, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +e: Fl.Val, +fs: Fs(), +i: {Is.inner(c) == False{} : Bool}) -> Fits(Fl.State.step.of(bs, Fl.State{c, e, fs}), m):
  match c:
    case Fl.Code.ret{+a}:
      with.fits(Fl.Atom.val(e, a), v => Fl.Step.ret(bs, v, fs), m, +v => ret.fits(bs, m, w, v, fs))
    case Fl.Code.eval{+a}:
      with.fits(Fl.Atom.val(e, a), v => Fl.Step.eval(bs, v, fs), m, +v => eval.fits(Fl.Val.is_data(v), bs, m, w, v, fs))
    case Fl.Code.app{+d, +a, +b}:
      with2.fits(Fl.Atom.val(e, a), Fl.Atom.val(e, b), h => y => Fl.Step.app(bs, d, h, y, fs), m, +h => +y => app.fits(bs, m, w, d, h, y, fs))
    case Fl.Code.apply{+d, +a, +b}:
      with2.fits(Fl.Atom.val(e, a), Fl.Atom.val(e, b), h => y => Fl.Step.apply(bs, d, h, y, fs), m, +h => +y => apply.fits(bs, m, w, d, h, y, fs))
    case Fl.Code.jump{+g, +as}:
      with.fits(Fl.Atom.vals(e, as), v => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, v, fs), m, +v => enter.fits(Fl.Block.find(bs, g), Fl.Way.run{}, v, fs, m, found(bs, m, w, g)))
    case Fl.Code.min{+a, +b}:
      with2.fits(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.min(x, y, bs, fs), m, +x => +y => min.fits(x, y, bs, m, w, fs))
    case Fl.Code.stuck{}:
      Unit{}
    case Fl.Code.op{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.op{a, b}, e, fs}), m), i)
    case Fl.Code.open{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.open{a, b}, e, fs}), m), i)
    case Fl.Code.split{+a, +b, +d}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.split{a, b, d}, e, fs}), m), i)
    case Fl.Code.unpair{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.unpair{a, b}, e, fs}), m), i)
    case Fl.Code.pair{+a, +b, +d}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.pair{a, b, d}, e, fs}), m), i)
    case Fl.Code.data{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.data{a, b}, e, fs}), m), i)
    case Fl.Code.rfl{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.rfl{a, b}, e, fs}), m), i)
    case Fl.Code.norm{+a, +b}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.norm{a, b}, e, fs}), m), i)
    case Fl.Code.mat{+a, +b, +d, +g}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.mat{a, b, d, g}, e, fs}), m), i)
    case Fl.Code.arm{+a, +b, +d, +g, +h, +k}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.arm{a, b, d, g, h, k}, e, fs}), m), i)
    case Fl.Code.more{+a, +b, +d}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.more{a, b, d}, e, fs}), m), i)
    case Fl.Code.num{+a, +b, +d, +g}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.num{a, b, d, g}, e, fs}), m), i)
    case Fl.Code.test{+a, +b, +d, +g, +h}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.test{a, b, d, g, h}, e, fs}), m), i)
    case Fl.Code.len{+a, +b, +d}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.len{a, b, d}, e, fs}), m), i)
    case Fl.Code.at{+a, +b, +d, +g, +h}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.at{a, b, d, g, h}, e, fs}), m), i)
    case Fl.Code.put{+a, +b, +d, +g, +h, +k}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.put{a, b, d, g, h, k}, e, fs}), m), i)
    case Fl.Code.push{+a, +b, +d}:
      K.ft(Fits(Fl.State.step.of(bs, Fl.State{Fl.Code.push{a, b, d}, e, fs}), m), i)

def under.fits(s: Fl.Step, +n: Nat, +m: Nat, h: Under(s, n), +l: Le(n, m)) -> Fits(s, m):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +fs}}:
      K.le.trans(Size(c), 1n+Size(c), m, le.up(Size(c)), K.le.trans(1n+Size(c), n, m, h, l))
    case Fl.Step.done{_}:
      Unit{}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def step.if.fits(b: Bool, +bs: Bs(), +m: Nat, +w: Whole(bs, m), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), +i: {Is.inner(c) == b : Bool}, l: Le(Size(c), m)) -> Fits(Fl.State.step(bs, Fl.State{c, e, fs}), m):
  match b:
    case True{}:
      under.fits(Fl.State.step(bs, Fl.State{c, e, fs}), Size(c), m, inner(c, bs, e, fs, i), l)
    case False{}:
      fine.fits(Fl.State.is_fine(Fl.State{c, e, fs}), bs, Fl.State{c, e, fs}, m, leaver.fits(c, bs, m, w, e, fs, i))

# FACT: no step comes to a code that is larger than all blocks together
def keeps(+bs: Bs(), +m: Nat, +w: Whole(bs, m), s: Fl.State, l: Fits(Fl.Step.next{s}, m)) -> Fits(Fl.State.step(bs, s), m):
  match s:
    case Fl.State{+c, +e, +fs}:
      step.if.fits(Is.inner(c), bs, m, w, c, e, fs, {==}, l)

def run.fits(n: Nat, +bs: Bs(), +m: Nat, +w: Whole(bs, m), t: Fl.Step, l: Fits(t, m)) -> Fits(Fl.State.run(n, bs, t), m):
  match n t:
    case 0n Fl.Step.next{_}:
      l
    case 1n+(+p) Fl.Step.next{+s}:
      run.fits(p, bs, m, w, Fl.State.step(bs, s), keeps(bs, m, w, s, l))
    case 0n Fl.Step.done{_}:
      Unit{}
    case 1n+_ Fl.Step.done{_}:
      Unit{}
    case 0n Fl.Step.stuck{}:
      Unit{}
    case 1n+_ Fl.Step.stuck{}:
      Unit{}
    case 0n Fl.Step.wrong{}:
      Unit{}
    case 1n+_ Fl.Step.wrong{}:
      Unit{}

# The next call
# -------------

def Over(s: Fl.Step) -> Data:
  {Rf.is_next(s) == False{} : Bool}

# j is few, or the run from t has ended by then
def Soon(+m: Nat, +j: Nat, +bs: Bs(), +t: Fl.Step) -> Data:
  Either<&2, &2, Le(j, 1n+m), Over(Fl.State.run(1n+m, bs, t))>

def over.stays(+n: Nat, +bs: Bs(), +t: Fl.Step, +o: Over(t)) -> Over(Fl.State.run(n, bs, t)):
  %Equal.sym(Fl.Step, Fl.State.run(n, bs, t), t, Rf.run.end(n, bs, t, o)) : Over(_)
  o

def tail.over(m: MC(), +s: Fl.Step, h: Halts(m, s), +q: {m == None{} : MC()}) -> Over(s):
  match m:
    case None{}:
      h
    case Some{+c}:
      K.none.some(Ss.Call, Over(s), c, Equal.sym(MC(), Some{c}, None{}, q))

def under.none(s: Fl.Step, +n: Nat, h: Under(s, n), +l: Le(n, 0n)) -> Over(s):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +fs}}:
      K.ff(Over(Fl.Step.next{Fl.State{c, e, fs}}), K.le.trans(1n+Size(c), n, 0n, h, l))
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def under.pred(s: Fl.Step, +n: Nat, +p: Nat, h: Under(s, n), +l: Le(n, 1n+p)) -> Fits(s, p):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +fs}}:
      K.le.trans(1n+Size(c), n, 1n+p, h, l)
    case Fl.Step.done{_}:
      Unit{}
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def quiet.go(b: Bool, m: Nat, +j: Nat, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +fs: Fs(), +i: {Is.inner(c) == b : Bool}, +l: Le(Size(c), m), +q: {Ss.Tail.call(Fl.State{c, e, fs}) == None{} : MC()}, +r: Ta.Quiet(j, bs, Fl.State.step(bs, Fl.State{c, e, fs})),
  ih: @+p: Nat -> Fits(Fl.State.step(bs, Fl.State{c, e, fs}), p) -> {m == 1n+p : Nat} -> Soon(p, j, bs, Fl.State.step(bs, Fl.State{c, e, fs}))) -> Soon(m, 1n+j, bs, Fl.Step.next{Fl.State{c, e, fs}}):
  match b m:
    case False{} +m0:
      Inr{over.stays(m0, bs, Fl.State.step(bs, Fl.State{c, e, fs}), tail.over(Ss.Tail.call(Fl.State{c, e, fs}), Fl.State.step(bs, Fl.State{c, e, fs}), halts(bs, c, e, fs, i), q))}
    case True{} 0n:
      Inr{over.stays(0n, bs, Fl.State.step(bs, Fl.State{c, e, fs}), under.none(Fl.State.step(bs, Fl.State{c, e, fs}), Size(c), inner(c, bs, e, fs, i), l))}
    case True{} 1n+(+p):
      ih(p)(under.pred(Fl.State.step(bs, Fl.State{c, e, fs}), Size(c), p, inner(c, bs, e, fs, i), l))({==})

# FACT: a run that makes no call for j steps, from a code of at most m instructions: j is at most 1 + m, or the run has ended after so many steps
def quiet(j: Nat, +m: Nat, +bs: Bs(), t: Fl.Step, +q: Ta.Quiet(j, bs, t), +l: Fits(t, m)) -> Soon(m, j, bs, t):
  match j t:
    case 0n +t0:
      Inl{K.le.of_zero(1n+m)}
    case 1n+(+i) Fl.Step.next{Fl.State{+c, +e, +fs}}:
      (a, +r) = q
      quiet.go(Is.inner(c), m, i, bs, c, e, fs, {==}, l, a, r, +p => f => _ => quiet(i, p, bs, Fl.State.step(bs, Fl.State{c, e, fs}), r, f))
    case 1n+(+i) Fl.Step.done{_}:
      Inr{{==}}
    case 1n+(+i) Fl.Step.stuck{}:
      Inr{{==}}
    case 1n+(+i) Fl.Step.wrong{}:
      Inr{{==}}
