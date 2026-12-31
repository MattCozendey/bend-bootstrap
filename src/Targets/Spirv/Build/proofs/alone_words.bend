# The words of the next call
# ==========================
#
# Where a call goes over into the next one with no step of Flow, it has at most 17 words more; where Flow made steps, the words of the next call are those of the state, and two for the bottom frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Li
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_words.bend as Wo
import ../../../../Compiler/Select/proofs/sim_chain.bend as Ch
import ../../../../Compiler/Select/proofs/sim_reval.bend as Ev
import ../../../../Compiler/Select/proofs/sim_rapply2.bend as Ap
import ../../../../Compiler/Select/proofs/sim_rcall.bend as Rc

def Fms() -> Data:
  List<&2, Fl.Frame>

def Goal(+c: Ss.Call, +d: Ss.Call) -> Data:
  Gc.Le(Rd.Call.words(d), Nat.add(Nu.n17(), Rd.Call.words(c)))

# is the call of a pass
def Passed(t: Th.Then, d: Ss.Call) -> Data:
  match t:
    case Th.Then.pass{e}:
      {e == d : Ss.Call}
    case _:
      Empty

def passed(+t: Th.Then, +d: Ss.Call, +e: {t == Th.Then.pass{d} : Th.Then}) -> Passed(t, d):
  %Equal.sym(Th.Then, t, Th.Then.pass{d}, e) : Passed(_, d)
  {==}

def eval.pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +v: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.Pair.then(dead, q, a, b, fs), d)) -> Goal(Ss.Call.eval{v, fs}, d):
  match dead:
    case True{}:
      Empty.absurd(Goal(Ss.Call.eval{v, fs}, d), h)
    case False{}:
      Empty.absurd(Goal(Ss.Call.eval{v, fs}, d), h)

def eval.two(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.Two.then(t, v, fs), d)) -> Goal(Ss.Call.eval{v, fs}, d):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), q, a, b, v, fs, d, h)
    case None{}:
      %h : Goal(Ss.Call.eval{v, fs}, _)
      Ev.give.words(v, fs)

def eval.not(v: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.Not.then(v, fs), d)) -> Goal(Ss.Call.eval{v, fs}, d):
  match v:
    case Fl.Val.lab{+k1}:
      eval.two(Fl.Val.two(Fl.Val.lab{k1}), Fl.Val.lab{k1}, fs, d, h)
    case Fl.Val.rfl{}:
      eval.two(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs, d, h)
    case Fl.Val.opq{}:
      eval.two(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs, d, h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      eval.two(Fl.Val.two(Fl.Val.tup{q1, a1, b1}), Fl.Val.tup{q1, a1, b1}, fs, d, h)
    case Fl.Val.ctor{+k1, +vs1}:
      eval.two(Fl.Val.two(Fl.Val.ctor{k1, vs1}), Fl.Val.ctor{k1, vs1}, fs, d, h)
    case Fl.Val.nat{+n1}:
      eval.two(Fl.Val.two(Fl.Val.nat{n1}), Fl.Val.nat{n1}, fs, d, h)
    case Fl.Val.u32{+u1}:
      eval.two(Fl.Val.two(Fl.Val.u32{u1}), Fl.Val.u32{u1}, fs, d, h)
    case Fl.Val.word{+n1, +w1}:
      eval.two(Fl.Val.two(Fl.Val.word{n1, w1}), Fl.Val.word{n1, w1}, fs, d, h)
    case Fl.Val.odd{+k1}:
      eval.two(Fl.Val.two(Fl.Val.odd{k1}), Fl.Val.odd{k1}, fs, d, h)
    case Fl.Val.fun{+f1, +vs1}:
      eval.two(Fl.Val.two(Fl.Val.fun{f1, vs1}), Fl.Val.fun{f1, vs1}, fs, d, h)
    case Fl.Val.exp{+f1, +vs1}:
      %h : Goal(Ss.Call.eval{Fl.Val.exp{f1, vs1}, fs}, _)
      Sh.le.up(Nu.n17(), Gc.Tree.words(Re.Pair.trees(Re.Tree.of(Fl.Val.exp{f1, vs1}), Re.Frames.tree(fs))))
    case Fl.Val.nil{}:
      eval.two(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs, d, h)
    case Fl.Val.con{+a1, +b1}:
      eval.two(Fl.Val.two(Fl.Val.con{a1, b1}), Fl.Val.con{a1, b1}, fs, d, h)

def eval.any(data: Bool, +v: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.Eval.then(data, v, fs), d)) -> Goal(Ss.Call.eval{v, fs}, d):
  match data:
    case True{}:
      %h : Goal(Ss.Call.eval{v, fs}, _)
      Ev.give.words(v, fs)
    case False{}:
      eval.not(v, fs, d, h)

def rest.words(rest: Fl.Val, +t: Bool, +v: Fl.Val, +a: Fl.Val, +q: List<&2, Word(8n)>, +fs: Fms()) -> Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q}, Fl.Val.con{a, rest}}, fs}, Ss.Call.call{t, q, v, a, Fl.Step.apply.rest(t, rest, fs)}):
  match rest:
    case Fl.Val.lab{+k1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{k1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.rfl{}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.rfl{}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.opq{}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.opq{}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q1, a1, b1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.ctor{+k1, +vs1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.nat{+n1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{n1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.u32{+u1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{u1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.word{+n1, +w1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.word{n1, w1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.odd{+k1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.odd{k1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.fun{+f1, +vs1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.fun{f1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.exp{+f1, +vs1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.exp{f1, vs1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.nil{}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.V{1n}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})
    case Fl.Val.con{+a1, +b1}:
      Li.lin([Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Frames.tree(fs)), Gc.Tree.words(Re.Tree.of(Fl.Val.con{a1, b1}))], Li.P{Li.C{0n}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.P{Li.C{3n}, Li.P{Li.C{0n}, Li.P{Li.V{2n}, Li.P{Li.V{3n}, Li.C{0n}}}}}, Li.C{0n}}}}}, Li.P{Li.C{Nu.n17()}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.C{0n}, Li.P{Li.P{Li.C{2n}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{0n}}}}, Li.C{0n}}}}, Li.P{Li.V{2n}, Li.C{0n}}}}}, Nil{}, Unit{}, {==})

def list.any(xs: Fl.Val, +t: Bool, +v: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.List.then(t, v, xs, fs), d)) -> Goal(Ss.Call.apply{t, v, xs, fs}, d):
  match xs:
    case Fl.Val.lab{+k1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.lab{k1}, fs}, d), h)
    case Fl.Val.rfl{}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.rfl{}, fs}, d), h)
    case Fl.Val.opq{}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.opq{}, fs}, d), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.tup{q1, a1, b1}, fs}, d), h)
    case Fl.Val.ctor{+k1, +vs1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.ctor{k1, vs1}, fs}, d), h)
    case Fl.Val.nat{+n1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.nat{n1}, fs}, d), h)
    case Fl.Val.u32{+u1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.u32{u1}, fs}, d), h)
    case Fl.Val.word{+n1, +w1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.word{n1, w1}, fs}, d), h)
    case Fl.Val.odd{+k1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.odd{k1}, fs}, d), h)
    case Fl.Val.fun{+f1, +vs1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.fun{f1, vs1}, fs}, d), h)
    case Fl.Val.exp{+f1, +vs1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.exp{f1, vs1}, fs}, d), h)
    case Fl.Val.nil{}:
      %h : Goal(Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, _)
      Ap.give.words(t, v, fs)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.lab{+k3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.lab{k3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.rfl{}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.rfl{}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.opq{}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.opq{}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.tup{+q3, +a3, +b3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.tup{q3, a3, b3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.ctor{+k3, +vs3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.ctor{k3, vs3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.nat{+n3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.nat{n3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.u32{+u3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.u32{u3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.word{+n3, +w3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.word{n3, w3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.odd{+k3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.odd{k3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.fun{+f3, +vs3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.fun{f3, vs3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.exp{+f3, +vs3}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.exp{f3, vs3}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.nil{}}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.nil{}}, fs}, d), h)
    case Fl.Val.con{Fl.Val.lab{+k2}, Fl.Val.con{+a3, +b3}}:
      %h : Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{k2}, Fl.Val.con{a3, b3}}, fs}, _)
      rest.words(b3, t, v, a3, k2, fs)
    case Fl.Val.con{Fl.Val.rfl{}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.rfl{}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.opq{}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.opq{}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.tup{+q2, +a2, +b2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.tup{q2, a2, b2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.ctor{+k2, +vs2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.ctor{k2, vs2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.nat{+n2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.nat{n2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.u32{+u2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.u32{u2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.word{+n2, +w2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.word{n2, w2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.odd{+k2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.odd{k2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.fun{+f2, +vs2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.fun{f2, vs2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.exp{+f2, +vs2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.exp{f2, vs2}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.nil{}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.nil{}, b1}, fs}, d), h)
    case Fl.Val.con{Fl.Val.con{+a2, +b2}, +b1}:
      Empty.absurd(Goal(Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.con{a2, b2}, b1}, fs}, d), h)

def app.any(f: Fl.Val, +t: Bool, +q: List<&2, Word(8n)>, +d0: Bool, +x: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.App.then(d0, f, x, fs), d)) -> Goal(Ss.Call.call{t, q, f, x, fs}, d):
  match f:
    case Fl.Val.lab{+k1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.lab{k1}, x, fs}, d), h)
    case Fl.Val.rfl{}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.rfl{}, x, fs}, d), h)
    case Fl.Val.opq{}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.opq{}, x, fs}, d), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.tup{q1, a1, b1}, x, fs}, d), h)
    case Fl.Val.ctor{+k1, +vs1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.ctor{k1, vs1}, x, fs}, d), h)
    case Fl.Val.nat{+n1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.nat{n1}, x, fs}, d), h)
    case Fl.Val.u32{+u1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.u32{u1}, x, fs}, d), h)
    case Fl.Val.word{+n1, +w1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.word{n1, w1}, x, fs}, d), h)
    case Fl.Val.odd{+k1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.odd{k1}, x, fs}, d), h)
    case Fl.Val.fun{+f1, +vs1}:
      %h : Goal(Ss.Call.call{t, q, Fl.Val.fun{f1, vs1}, x, fs}, _)
      Rc.words(d0, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(x), Re.Frames.tree(fs), Nt.Wd.lab{q})
    case Fl.Val.exp{+f1, +vs1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.exp{f1, vs1}, x, fs}, d), h)
    case Fl.Val.nil{}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.nil{}, x, fs}, d), h)
    case Fl.Val.con{+a1, +b1}:
      Empty.absurd(Goal(Ss.Call.call{t, q, Fl.Val.con{a1, b1}, x, fs}, d), h)

def call.any(dead: Bool, t: Bool, +q: List<&2, Word(8n)>, +f: Fl.Val, +x: Fl.Val, +fs: Fms(), +d: Ss.Call, h: Passed(Th.Apply.then(dead, t, f, x, fs), d)) -> Goal(Ss.Call.call{t, q, f, x, fs}, d):
  match dead t:
    case True{} +t0:
      app.any(f, t0, q, True{}, x, fs, d, h)
    case False{} False{}:
      app.any(f, False{}, q, False{}, x, fs, d, h)
    case False{} True{}:
      Empty.absurd(Goal(Ss.Call.call{True{}, q, f, x, fs}, d), h)

def pass.of(c: Ss.Call, +d: Ss.Call, h: Passed(Th.Call.then(c), d)) -> Goal(c, d):
  match c:
    case Ss.Call.done{+v}:
      Empty.absurd(Goal(Ss.Call.done{v}, d), h)
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Empty.absurd(Goal(Ss.Call.block{f, w, vs, fs}, d), h)
    case Ss.Call.eval{+v, +fs}:
      eval.any(Fl.Val.is_data(v), v, fs, d, h)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list.any(xs, t, f, fs, d, h)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      call.any(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, q, f, x, fs, d, h)

# FACT
def over(+c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d), good: Ss.T(Ss.Call.is_good(c))) -> Goal(c, d):
  match h:
    case Inl{+e}:
      pass.of(c, d, passed(Th.Call.then(c), d, e))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+ec, Tuple{+ed, _}}}}}}:
      +good2 = {(%ec : Ss.T(Ss.Call.is_good(_)); good) : Ss.T(Ss.Call.is_good(Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}))}
      %Equal.sym(Ss.Call, c, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, ec) : Goal(_, d)
      %Equal.sym(Ss.Call, d, Ss.Call.eval{Th.Pair.val(k, vs), fs}, ed) : Goal(Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, _)
      Ch.less(k, vs, fs, K.and.r(Fl.Val.is_term(Fl.Val.ctor{k, vs}), Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{}), K.and.l(Fl.Val.is_term(Fl.Val.ctor{k, vs}) && Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{}), Re.Frames.are_good(fs), good2)))

# FACT
def in(+s: Fl.State, +d: Ss.Call, h: Th.Ends.in(s, d), good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)):
  match h:
    case Inl{+e}:
      Wo.tail(s, d, e, good)
    case Inr{Tuple{+v, Tuple{+fs, Tuple{+es, +ed}}}}:
      +good2 = {(%ed : Ss.T(Ss.Call.is_good(_)); good) : Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs}))}
      %Equal.sym(Fl.State, s, Th.Eval.state(v, fs), es) : Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(_))
      %Equal.sym(Ss.Call, d, Ss.Call.eval{v, fs}, ed) : Gc.Le(Rd.Call.words(_), 2n+Fs.State.words(Th.Eval.state(v, fs)))
      Wo.eval(v, fs, good2)
