# flat: tools for the instructions
# ================================
#
# A step of K, and what the plain code does beside it.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/act_spec.bend as A
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as W
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/tab_nat.bend as Tn
import ../../Drive/proofs/world_rounds.bend as Wr
import ../impl.bend as Fa
# the law run.sane is filled in this file
import ../../Drive/proofs/run_sane.bend as Rs

# Codes that are stuck
# --------------------
#
# Flat writes no instruction before a code that is stuck.

def with.use(d: Fl.Code, -f: Fl.Code -> Fl.Code, -P: Fl.Code -> Type, a: @e: {d == Fl.Code.stuck{} : Fl.Code} -> P(Fl.Code.stuck{}), b: P(f(d))) -> P(Fa.Code.with(d, f)):
  match d:
    case Fl.Code.stuck{}:
      a({==})
    case Fl.Code.op{_, _}:
      b
    case Fl.Code.push{_, _, _}:
      b
    case Fl.Code.open{_, _}:
      b
    case Fl.Code.split{_, _, _}:
      b
    case Fl.Code.unpair{_, _}:
      b
    case Fl.Code.pair{_, _, _}:
      b
    case Fl.Code.data{_, _}:
      b
    case Fl.Code.rfl{_, _}:
      b
    case Fl.Code.mat{_, _, _, _}:
      b
    case Fl.Code.norm{_, _}:
      b
    case Fl.Code.arm{_, _, _, _, _, _}:
      b
    case Fl.Code.more{_, _, _}:
      b
    case Fl.Code.num{_, _, _, _}:
      b
    case Fl.Code.test{_, _, _, _, _}:
      b
    case Fl.Code.len{_, _, _}:
      b
    case Fl.Code.at{_, _, _, _, _}:
      b
    case Fl.Code.put{_, _, _, _, _, _}:
      b
    case Fl.Code.ret{_}:
      b
    case Fl.Code.eval{_}:
      b
    case Fl.Code.app{_, _, _}:
      b
    case Fl.Code.apply{_, _, _}:
      b
    case Fl.Code.jump{_, _}:
      b
    case Fl.Code.min{_, _}:
      b

def or.use(c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -P: Fl.Code -> Type, a: @e: {c == Fl.Code.stuck{} : Fl.Code} -> @e2: {d == Fl.Code.stuck{} : Fl.Code} -> P(Fl.Code.stuck{}), b: P(f(c, d))) -> P(Fa.Code.or(c, d, f)):
  match c d:
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      a({==})({==})
    case Fl.Code.stuck{} Fl.Code.op{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.push{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.open{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.split{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.unpair{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.pair{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.data{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.rfl{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.mat{_, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.norm{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.arm{_, _, _, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.more{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.num{_, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.test{_, _, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.len{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.at{_, _, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.put{_, _, _, _, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.ret{_}:
      b
    case Fl.Code.stuck{} Fl.Code.eval{_}:
      b
    case Fl.Code.stuck{} Fl.Code.app{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.apply{_, _, _}:
      b
    case Fl.Code.stuck{} Fl.Code.jump{_, _}:
      b
    case Fl.Code.stuck{} Fl.Code.min{_, _}:
      b
    case Fl.Code.op{_, _} _:
      b
    case Fl.Code.push{_, _, _} _:
      b
    case Fl.Code.open{_, _} _:
      b
    case Fl.Code.split{_, _, _} _:
      b
    case Fl.Code.unpair{_, _} _:
      b
    case Fl.Code.pair{_, _, _} _:
      b
    case Fl.Code.data{_, _} _:
      b
    case Fl.Code.rfl{_, _} _:
      b
    case Fl.Code.mat{_, _, _, _} _:
      b
    case Fl.Code.norm{_, _} _:
      b
    case Fl.Code.arm{_, _, _, _, _, _} _:
      b
    case Fl.Code.more{_, _, _} _:
      b
    case Fl.Code.num{_, _, _, _} _:
      b
    case Fl.Code.test{_, _, _, _, _} _:
      b
    case Fl.Code.len{_, _, _} _:
      b
    case Fl.Code.at{_, _, _, _, _} _:
      b
    case Fl.Code.put{_, _, _, _, _, _} _:
      b
    case Fl.Code.ret{_} _:
      b
    case Fl.Code.eval{_} _:
      b
    case Fl.Code.app{_, _, _} _:
      b
    case Fl.Code.apply{_, _, _} _:
      b
    case Fl.Code.jump{_, _} _:
      b
    case Fl.Code.min{_, _} _:
      b

# the state s, from which the program does not go on, is the end of its run
def runs.end.of(j: Nat, +p: Fs.Prog, +s: Fl.State, +e: Fl.State, -G: Fl.State -> Data, r: {Fl.State.run(j, Fs.Prog.blocks(p), Fl.Step.next{s}) == Fl.Step.next{e} : Fl.Step}, +k: {Kt.is_next(Fl.State.step(Fs.Prog.blocks(p), s)) == False{} : Bool}, g: G(e)) -> G(s):
  match j:
    case 0n:
      %Equal.sym(Fl.State, s, e, Kt.next.inj(s, e, r)) : G(_)
      g
    case 1n+(+i):
      Kt.no.next(G(s), i, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), s), k, e, r)

def runs.end(+p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, +s: Fl.State, h: N.Runs(p, x, n, q, s), k: {Kt.is_next(Fl.State.step(Fs.Prog.blocks(p), s)) == False{} : Bool}) -> N.End.right(s, x, n, q):
  match h:
    case Tuple{+j, Tuple{+e, Tuple{r, Tuple{_, g}}}}:
      runs.end.of(j, p, s, e, z => N.End.right(z, x, n, q), r, k, g)

# K is stuck where a right code is
def stuck.back(+p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: N.Runs(p, x, n, q, Fl.State{Fl.Code.stuck{}, env, fs})) -> R.Stuck(x):
  Tk.snd({Fl.State.step(Nil{}, Fl.State{Fl.Code.stuck{}, env, fs}) == Fl.Step.stuck{} : Fl.Step}, R.Stuck(x), runs.end(p, x, n, q, Fl.State{Fl.Code.stuck{}, env, fs}, h, {==}))

def stuck.runs(-p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: R.Stuck(x)) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.stuck{}, env, fs}):
  Kt.end(p, x, n, q, Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, h))

# the code d comes after the instruction f, and goes on with the values env2 and the frames
# fs2. go: what the instruction does
def with.runs(+d: Fl.Code, -f: Fl.Code -> Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +env2: Fl.Val, +fs2: List<&2, Fl.Frame>, +h: N.Runs(p, x, n, q, Fl.State{d, env2, fs2}),
  go: N.Runs(p, x, n, q, Fl.State{f(d), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Code.with(d, f), env, fs}):
  with.use(d, f, z => N.Runs(p, x, n, q, Fl.State{z, env, fs}), e => stuck.runs(p, x, n, q, env, fs, stuck.back(p, x, n, q, env2, fs2, (%e : N.Runs(p, x, n, q, Fl.State{_, env2, fs2}); h))), go)

# the program does an instruction that counts no word, and goes on from the state s2
def quiet(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -s: Fl.State, -s2: Fl.State, +e: {Fl.State.step(Fs.Prog.blocks(p), s) == Fl.Step.next{s2} : Fl.Step}, +w: {0n == Fs.State.words(s) : Nat}, h: N.Runs(p, x, n, q, s2)) -> N.Runs(p, x, n, q, s):
  match h:
    case Tuple{+j, Tuple{+t, Tuple{r, Tuple{v, g}}}}:
      (1n+j, (t, ((%Equal.sym(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), s), Fl.Step.next{s2}, e) : {Fl.State.run(j, Fs.Prog.blocks(p), _) == Fl.Step.next{t} : Fl.Step}; r),
        ((%w : R.Ever(x, Nat.max(_, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), s)))); (%Equal.sym(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), s), Fl.Step.next{s2}, e) : R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), _)); v)), g))))

# the block is stuck too, at the instruction or before it
def with.stuck(+d: Fl.Code, -f: Fl.Code -> Fl.Code, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: R.Stuck(x), go: N.Runs(p, x, n, q, Fl.State{f(d), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Code.with(d, f), env, fs}):
  with.use(d, f, z => N.Runs(p, x, n, q, Fl.State{z, env, fs}), _ => stuck.runs(p, x, n, q, env, fs, h), go)

# the same for the two codes c and d after an instruction f
def or.first(+c: Fl.Code, +d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +env2: Fl.Val, +fs2: List<&2, Fl.Frame>, +h: N.Runs(p, x, n, q, Fl.State{c, env2, fs2}),
  go: N.Runs(p, x, n, q, Fl.State{f(c, d), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Code.or(c, d, f), env, fs}):
  or.use(c, d, f, z => N.Runs(p, x, n, q, Fl.State{z, env, fs}), e => _ => stuck.runs(p, x, n, q, env, fs, stuck.back(p, x, n, q, env2, fs2, (%e : N.Runs(p, x, n, q, Fl.State{_, env2, fs2}); h))), go)

def or.second(+c: Fl.Code, +d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +env2: Fl.Val, +fs2: List<&2, Fl.Frame>, +h: N.Runs(p, x, n, q, Fl.State{d, env2, fs2}),
  go: N.Runs(p, x, n, q, Fl.State{f(c, d), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Code.or(c, d, f), env, fs}):
  or.use(c, d, f, z => N.Runs(p, x, n, q, Fl.State{z, env, fs}), _ => e => stuck.runs(p, x, n, q, env, fs, stuck.back(p, x, n, q, env2, fs2, (%e : N.Runs(p, x, n, q, Fl.State{_, env2, fs2}); h))), go)

def or.stuck(+c: Fl.Code, +d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: R.Stuck(x), go: N.Runs(p, x, n, q, Fl.State{f(c, d), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Code.or(c, d, f), env, fs}):
  or.use(c, d, f, z => N.Runs(p, x, n, q, Fl.State{z, env, fs}), _ => _ => stuck.runs(p, x, n, q, env, fs, h), go)

# Steps of K
# ----------

# after its next step from the state s, K held the words of s
def gets.now(+x: R.Cx, +n: Nat, +m: Nat, +s: Cd.State, +p: Cd.Step, +c: Nat, +w: Nat, l: R.True(Nat.is_le(n, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, e2: {Cd.State.step(R.Cx.defs(x), s) == p : Cd.Step},
  v: {Sp.State.words(R.Cx.defs(x), s) == Some{w} : Maybe<&2, Nat>}) -> N.Gets(x, n, p, c, w):
  (1n+m, (Wr.le.lt(n, m, l), (Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.State.step(R.Cx.defs(x), s), p, Ru.at.next(x, m, s, e), e2),
    Kt.held.more(x, 1n+m, 0n, c, w, Tn.le.zero(c), Ru.held.now(x, m, s, e, w, v)))))

# K is stuck after its next step
def stuck.now(+x: R.Cx, +m: Nat, +s: Cd.State, e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, st: {Cd.State.step(R.Cx.defs(x), s) == Cd.Step.stuck{} : Cd.Step}) -> R.Stuck(x):
  (1n+m, Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.State.step(R.Cx.defs(x), s), Cd.Step.stuck{}, Ru.at.next(x, m, s, e), st))

# the next step of K from the state s is not wrong
def step.fine(+x: R.Cx, real: N.Real(x), +m: Nat, +s: Cd.State, e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}) -> {R.Step.is_wrong(Cd.State.step(R.Cx.defs(x), s)) == False{} : Bool}:
  %Ru.at.next(x, m, s, e) : {R.Step.is_wrong(_) == False{} : Bool}
  Tk.fst(R.Fine(x, 1n+m), A.Takes(R.Cx.at(x, m), R.Cx.defs(x)), Tk.snd(R.Fine(x, m), R.P2(R.Fine(x, 1n+m), A.Takes(R.Cx.at(x, m), R.Cx.defs(x))), W.run.sane(x, real, m)))
