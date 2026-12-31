# The program comes to each call that its joined blocks come to
# =============================================================
#
# Where a run of the blocks that Select made is at the end of a block, and calls d, the run of the blocks of the program
# comes to the end of a block that calls d too, with the same values and the same frames (or it is wrong). The laws of
# Select say this of the ends of a turn only; here it holds at each call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Recode/proofs/end.bend as Re
import ../../../../Compiler/Recode/proofs/run.bend as Rr
import ../../../../Compiler/Recode/proofs/turn.bend as Rt
import ../../../../Compiler/Recode/proofs/twin.bend as Tw
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_run.bend as Jr
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/join_turn.bend as Jt
import ../../../../Compiler/Select/proofs/join_turns.bend as Ju
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walk_flow.bend as Wf
import ../../../../Compiler/Select/proofs/walk_wrong.bend as Wr
import ../../../Wasm/tuning.bend as Tune
import ./value_joined.bend as Vj

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Ex(-A: Data, -P: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, x => P(x)>

def Bs() -> Data:
  List<&2, Fl.Block>

# Where a run comes to
# --------------------

def Is.tail(+t: Fl.Step, +d: Ss.Call) -> Data:
  Ex(Fl.State, u => K.P2({t == Fl.Step.next{u} : Fl.Step}, {Ss.Tail.call(u) == Some{d} : Ta.MC()}))

# the run from s is wrong, or it comes to the end of a block that calls d
def Comes(+bs: Bs(), +s: Fl.Step, +d: Ss.Call) -> Data:
  Either<&2, &2, Vj.Wrong(bs, s), Ex(Nat, m => Is.tail(Fl.State.run(m, bs, s), d))>

# after m steps the run from s is at the end u of a block, and its next step is the call d
def To(+bs: Bs(), +s: Fl.Step, +d: Ss.Call) -> Data:
  Ex(Nat, +m => Ex(Fl.State, +u => K.P2({Fl.State.run(m, bs, s) == Fl.Step.next{u} : Fl.Step}, K.P2({Ss.Tail.call(u) == Some{d} : Ta.MC()}, {Fl.State.run(1n+m, bs, s) == Ss.Call.step(bs, d) : Fl.Step}))))

# the run from s is wrong, or it does the call d
def Does(+bs: Bs(), +s: Fl.Step, +d: Ss.Call) -> Data:
  Either<&2, &2, Vj.Wrong(bs, s), To(bs, s, d)>

def is.tail(t: Fl.Step, +d: Ss.Call, e: {Ta.Step.tail(t) == Some{d} : Ta.MC()}) -> Is.tail(t, d):
  match t:
    case Fl.Step.next{+u}:
      (u, ({==}, e))
    case Fl.Step.done{+v}:
      K.none.some(Ss.Call, Is.tail(Fl.Step.done{v}, d), d, e)
    case Fl.Step.stuck{}:
      K.none.some(Ss.Call, Is.tail(Fl.Step.stuck{}, d), d, e)
    case Fl.Step.wrong{}:
      K.none.some(Ss.Call, Is.tail(Fl.Step.wrong{}, d), d, e)

def comes.later(+i: Nat, +bs: Bs(), +s: Fl.Step, +d: Ss.Call, h: Comes(bs, Fl.State.run(i, bs, s), d)) -> Comes(bs, s, d):
  match h:
    case Inl{Tuple{+m, w}}:
      Inl{(Nat.add(i, m), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, m), bs, s), Fl.State.run(m, bs, Fl.State.run(i, bs, s)), Wf.run.add(i, m, bs, s)) : {_ == Fl.Step.wrong{} : Fl.Step}; w))}
    case Inr{Tuple{+m, w}}:
      Inr{(Nat.add(i, m), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, m), bs, s), Fl.State.run(m, bs, Fl.State.run(i, bs, s)), Wf.run.add(i, m, bs, s)) : Is.tail(_, d); w))}

# Two numbers of steps
# --------------------

def Pos(+j: Nat, +n: Nat) -> Data:
  Either<&2, &2, {j == n : Nat}, Ex(Nat, k => {1n+Nat.add(j, k) == n : Nat})>

def pos.next(+j: Nat, +n: Nat, h: Pos(j, n)) -> Pos(1n+j, 1n+n):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Nat, Nat, x => 1n+x, j, n, e)}
    case Inr{Tuple{+k, e}}:
      Inr{(k, Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(j, k), n, e))}

# a run that ended is at no tail
def ended(-G: Type, +n: Nat, +bs: Bs(), +t: Fl.Step, +d: Ss.Call, r: {t == Fl.State.run(n, bs, t) : Fl.Step}, no: {None{} == Ta.Step.tail(t) : Ta.MC()}, e: {Ta.Step.tail(Fl.State.run(n, bs, t)) == Some{d} : Ta.MC()}) -> G:
  K.none.some(Ss.Call, G, d, Equal.trans(Ta.MC(), None{}, Ta.Step.tail(t), Some{d}, no, (%Equal.sym(Fl.Step, t, Fl.State.run(n, bs, t), r) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}; e)))

# when the first j states call nothing and the state n does, n is j or later
def place(j: Nat, n: Nat, +bs: Bs(), t: Fl.Step, q: Ta.Quiet(j, bs, t), +d: Ss.Call, e: {Ta.Step.tail(Fl.State.run(n, bs, t)) == Some{d} : Ta.MC()}) -> Pos(j, n):
  match j n t:
    case 0n 0n _:
      Inl{{==}}
    case 0n 1n+(+k) _:
      Inr{(k, {==})}
    case 1n+(+i) 0n Fl.Step.next{+v}:
      (a, _) = q
      K.none.some(Ss.Call, Pos(1n+i, 0n), d, Equal.trans(Ta.MC(), None{}, Ss.Tail.call(v), Some{d}, Equal.sym(Ta.MC(), Ss.Tail.call(v), None{}, a), e))
    case 1n+(+i) 1n+(+k) Fl.Step.next{+v}:
      (_, r) = q
      pos.next(i, k, place(i, k, bs, Fl.State.step(bs, v), r, d, e))
    case 1n+(+i) 0n Fl.Step.done{+v}:
      ended(Pos(1n+i, 0n), 0n, bs, Fl.Step.done{v}, d, Wf.end.done(0n, bs, v), {==}, e)
    case 1n+(+i) 0n Fl.Step.stuck{}:
      ended(Pos(1n+i, 0n), 0n, bs, Fl.Step.stuck{}, d, Wf.end.stuck(0n, bs), {==}, e)
    case 1n+(+i) 0n Fl.Step.wrong{}:
      ended(Pos(1n+i, 0n), 0n, bs, Fl.Step.wrong{}, d, Wf.end.wrong(0n, bs), {==}, e)
    case 1n+(+i) 1n+(+k) Fl.Step.done{+v}:
      ended(Pos(1n+i, 1n+k), 1n+k, bs, Fl.Step.done{v}, d, Wf.end.done(1n+k, bs, v), {==}, e)
    case 1n+(+i) 1n+(+k) Fl.Step.stuck{}:
      ended(Pos(1n+i, 1n+k), 1n+k, bs, Fl.Step.stuck{}, d, Wf.end.stuck(1n+k, bs), {==}, e)
    case 1n+(+i) 1n+(+k) Fl.Step.wrong{}:
      ended(Pos(1n+i, 1n+k), 1n+k, bs, Fl.Step.wrong{}, d, Wf.end.wrong(1n+k, bs), {==}, e)

# One block, then the others
# --------------------------

def At(+n: Nat, +bs: Bs(), +t: Fl.Step, +d: Ss.Call) -> Data:
  {Ta.Step.tail(Fl.State.run(n, bs, t)) == Some{d} : Ta.MC()}

def fewer(+j: Nat, +k: Nat, +n: Nat, +f: Nat, e: {1n+Nat.add(j, k) == n : Nat}, l: T(Nat.is_lt(n, 1n+f))) -> T(Nat.is_lt(k, f)):
  K.le.lt.lt(k, Nat.add(j, k), f, K.le.right(j, k), (%Equal.sym(Nat, 1n+Nat.add(j, k), n, e) : T(Nat.is_lt(_, 1n+f)); l))

# both blocks end after 1+i and 1+j steps. more: the rest of the runs
def met.of(+i: Nat, +j: Nat, +n: Nat, +f: Nat, +as: Bs(), +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, +l: T(Nat.is_lt(n, 1n+f)), +e: At(n, bs, t, d), g: {Ta.Step.tail(Fl.State.run(i, as, s)) == Ta.Step.tail(Fl.State.run(j, bs, t)) : Ta.MC()},
  more: @+k: Nat -> T(Nat.is_lt(k, f)) -> At(k, bs, Fl.State.run(1n+j, bs, t), d) -> Comes(as, Fl.State.run(1n+i, as, s), d), h: Pos(j, n)) -> Comes(as, s, d):
  match h:
    case Inl{q}:
      Inr{(i, is.tail(Fl.State.run(i, as, s), d, Equal.trans(Ta.MC(), Ta.Step.tail(Fl.State.run(i, as, s)), Ta.Step.tail(Fl.State.run(j, bs, t)), Some{d}, g, (%Equal.sym(Nat, j, n, q) : At(_, bs, t, d); e))))}
    case Inr{Tuple{+k, +q}}:
      comes.later(1n+i, as, s, d, more(k, fewer(j, k, n, f, q, l),
        (%Wf.run.add(1n+j, k, bs, t) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}; %Equal.sym(Nat, 1n+Nat.add(j, k), n, q) : At(_, bs, t, d); e)))

def met(+i: Nat, +j: Nat, +n: Nat, +f: Nat, +as: Bs(), +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, +l: T(Nat.is_lt(n, 1n+f)), +e: At(n, bs, t, d), m: Ta.Meet(i, as, s, j, bs, t),
  more: @+k: Nat -> T(Nat.is_lt(k, f)) -> At(k, bs, Fl.State.run(1n+j, bs, t), d) -> Comes(as, Fl.State.run(1n+i, as, s), d)) -> Comes(as, s, d):
  (q, g) = m
  met.of(i, j, n, f, as, bs, s, t, d, l, e, g, more, place(j, n, bs, t, q, d, e))

# Joined blocks
# -------------

def join.on(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat, +f: Nat, +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, +l: T(Nat.is_lt(n, 1n+f)), +e: At(n, Js.Mid(~limits, p), t, d), k: Jr.Seg(~limits, p, s, t),
  more: @+k: Nat -> @+s1: Fl.Step -> @+t1: Fl.Step -> Jr.R(~limits, p, s1, t1) -> T(Nat.is_lt(k, f)) -> At(k, Js.Mid(~limits, p), t1, d) -> Comes(Js.Raw(p), s1, d)) -> Comes(Js.Raw(p), s, d):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{+r, Tuple{_, m}}}}}:
      met(i, j, n, f, Js.Raw(p), Js.Mid(~limits, p), s, t, d, l, e, m, +k => a => b => more(k, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(~limits, p), t), r, a, b))

def join.goes(~limits: Cfg.Limits, f: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +n: Nat, +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, r: Jr.R(~limits, p, s, t), +l: T(Nat.is_lt(n, f)), +e: At(n, Js.Mid(~limits, p), t, d)) -> Comes(Js.Raw(p), s, d):
  match f:
    case 0n:
      K.lt.zero(Comes(Js.Raw(p), s, d), n, l)
    case 1n+(+m):
      join.on(~limits, p, n, m, s, t, d, l, e, Jt.stretch(~limits, p, ok, s, t, r), +k => +s1 => +t1 => r1 => a => b => join.goes(~limits, m, p, ok, k, s1, t1, d, r1, a, b))

# Better codes
# ------------

def code.on(+p: Tw.Twin, +n: Nat, +f: Nat, +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, +l: T(Nat.is_lt(n, 1n+f)), +e: At(n, Tw.Mid(p), t, d), k: Rr.Seg(p, s, t),
  more: @+k: Nat -> @+s1: Fl.Step -> @+t1: Fl.Step -> Rr.R(p, s1, t1) -> T(Nat.is_lt(k, f)) -> At(k, Tw.Mid(p), t1, d) -> Comes(Tw.Raw(p), s1, d)) -> Comes(Tw.Raw(p), s, d):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{+r, Tuple{_, m}}}}}:
      met(i, j, n, f, Tw.Raw(p), Tw.Mid(p), s, t, d, l, e, m, +k => a => b => more(k, Fl.State.run(1n+i, Tw.Raw(p), s), Fl.State.run(1n+j, Tw.Mid(p), t), r, a, b))

def code.goes(f: Nat, +p: Tw.Twin, +ok: Tw.Ok(p), +n: Nat, +s: Fl.Step, +t: Fl.Step, +d: Ss.Call, r: Rr.R(p, s, t), +l: T(Nat.is_lt(n, f)), +e: At(n, Tw.Mid(p), t, d)) -> Comes(Tw.Raw(p), s, d):
  match f:
    case 0n:
      K.lt.zero(Comes(Tw.Raw(p), s, d), n, l)
    case 1n+(+m):
      code.on(p, n, m, s, t, d, l, e, Rt.stretch(p, ok, s, t, r), +k => +s1 => +t1 => r1 => a => b => code.goes(m, p, ok, k, s1, t1, d, r1, a, b))

# From one call
# -------------

def join.block(~limits: Cfg.Limits, w: Fl.Way, +p: Fs.Prog, +ok: Je.Ok(p), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) ->
  Jr.R(~limits, p, Ss.Call.step(Js.Raw(p), Ss.Call.block{f, w, vs, fs}), Ss.Call.step(Js.Mid(~limits, p), Ss.Call.block{f, w, vs, fs})):
  match w:
    case Fl.Way.fun{+d}:
      Je.app.of(~limits, Fl.Block.find(Js.Raw(p), f), Fl.Block.find(Js.Mid(~limits, p), f), p, f, d, vs, fs, {==}, Js.a_joined_block_is_the_block(~limits, p, ok, f))
    case Fl.Way.run{}:
      Je.enter(~limits, p, ok, f, Fl.Way.run{}, vs, fs)
    case Fl.Way.exp{}:
      Je.enter(~limits, p, ok, f, Fl.Way.exp{}, vs, fs)
    case Fl.Way.frame{}:
      Je.enter(~limits, p, ok, f, Fl.Way.frame{}, vs, fs)

def join.call(~limits: Cfg.Limits, c: Ss.Call, +p: Fs.Prog, +ok: Je.Ok(p)) -> Jr.R(~limits, p, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c)):
  match c:
    case Ss.Call.done{+v}:
      Inl{{==}}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      join.block(~limits, w, p, ok, f, vs, fs)
    case Ss.Call.eval{+v, +fs}:
      Je.eval(~limits, p, ok, v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      Je.apply(~limits, xs, p, ok, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      Je.apply.if(~limits, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, p, ok, f, x, fs)

def code.block(w: Fl.Way, +p: Tw.Twin, +ok: Tw.Ok(p), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Rr.R(p, Ss.Call.step(Tw.Raw(p), Ss.Call.block{f, w, vs, fs}), Ss.Call.step(Tw.Mid(p), Ss.Call.block{f, w, vs, fs})):
  match w:
    case Fl.Way.fun{+d}:
      Re.app.of(Fl.Block.find(Tw.Raw(p), f), Fl.Block.find(Tw.Mid(p), f), p, d, vs, fs, Tw.find(Tw.Raw(p), Tw.Mid(p), f, ok))
    case Fl.Way.run{}:
      Re.enter(p, ok, f, Fl.Way.run{}, vs, fs)
    case Fl.Way.exp{}:
      Re.enter(p, ok, f, Fl.Way.exp{}, vs, fs)
    case Fl.Way.frame{}:
      Re.enter(p, ok, f, Fl.Way.frame{}, vs, fs)

def code.call(c: Ss.Call, +p: Tw.Twin, +ok: Tw.Ok(p)) -> Rr.R(p, Ss.Call.step(Tw.Raw(p), c), Ss.Call.step(Tw.Mid(p), c)):
  match c:
    case Ss.Call.done{+v}:
      Inl{{==}}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      code.block(w, p, ok, f, vs, fs)
    case Ss.Call.eval{+v, +fs}:
      Re.eval(p, ok, v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      Re.apply(xs, p, ok, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      Re.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, p, ok, f, x, fs)

# the runs of both programs from the call c end alike
def same.call(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call) -> Vj.Same(~limits, p, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), Ss.Call.step(Js.New(~limits, p), c)):
  (+n => Vj.join.like(~limits, p, n, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), Jt.goes(~limits, n, p, ok, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), join.call(~limits, c, p, ok))),
    +n => Vj.code.like(Ju.Twin(~limits, p), n, Ss.Call.step(Js.Mid(~limits, p), c), Ss.Call.step(Js.New(~limits, p), c), Rt.goes(n, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p), Ss.Call.step(Js.Mid(~limits, p), c), Ss.Call.step(Js.New(~limits, p), c), code.call(c, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p)))))

# Both steps of Select
# --------------------

def wrong.back(+bs: Bs(), +ms: Bs(), +s: Fl.Step, +u: Fl.Step, +d: Ss.Call, h: Vj.Else(bs, s, bs, s, Fl.Step.wrong{})) -> Comes(bs, s, d):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{w}:
      Inl{w}

def both.if(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, +d: Ss.Call, h: Comes(Js.Mid(~limits, p), Ss.Call.step(Js.Mid(~limits, p), c), d)) -> Comes(Js.Raw(p), Ss.Call.step(Js.Raw(p), c), d):
  match h:
    case Inl{w}:
      wrong.back(Js.Raw(p), Js.Mid(~limits, p), Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), d,
        Vj.back(Js.Raw(p), Js.Mid(~limits, p), Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), Fl.Step.wrong{}, {==},
          +n => Vj.join.like(~limits, p, n, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), Jt.goes(~limits, n, p, ok, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), join.call(~limits, c, p, ok))), w))
    case Inr{Tuple{+m, Tuple{+u, Tuple{+e, +g}}}}:
      join.goes(~limits, 1n+m, p, ok, m, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), d, join.call(~limits, c, p, ok), K.lt.next(m),
        (%Equal.sym(Fl.Step, Fl.State.run(m, Js.Mid(~limits, p), Ss.Call.step(Js.Mid(~limits, p), c)), Fl.Step.next{u}, e) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}; g))

def both(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, +d: Ss.Call, +i: Nat, +e: At(i, Js.New(~limits, p), Ss.Call.step(Js.New(~limits, p), c), d)) -> Comes(Js.Raw(p), Ss.Call.step(Js.Raw(p), c), d):
  both.if(~limits, p, ok, c, d, code.goes(1n+i, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p), i, Ss.Call.step(Js.Mid(~limits, p), c), Ss.Call.step(Js.New(~limits, p), c), d, code.call(c, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p)), K.lt.next(i), e))

# The call
# --------

def fine.does(b: Bool, +bs: Bs(), +u: Fl.State, +d: Ss.Call, +f: {Fl.State.is_fine(u) == b : Bool}, g: {Fl.State.step.of(bs, u) == Ss.Call.step(bs, d) : Fl.Step}) -> Either<&2, &2, {Fl.State.step(bs, u) == Fl.Step.wrong{} : Fl.Step}, {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}>:
  match b:
    case True{}:
      Inr{(%Jr.fine.step(bs, u, f) : {_ == Ss.Call.step(bs, d) : Fl.Step}; g)}
    case False{}:
      Inl{Jr.bad.step(bs, u, f)}

def makes(+bs: Bs(), +u: Fl.State, +d: Ss.Call, m: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> {Fl.State.step.of(bs, u) == Ss.Call.step(bs, d) : Fl.Step}:
  match u:
    case Fl.State{+c, +e, +fs}:
      %m : Lp.Makes(bs, _, Fl.State.step.of(bs, Fl.State{c, e, fs}))
      Lp.tail.makes(c, e, fs, bs)

def last.step(+m: Nat, +bs: Bs(), +s: Fl.Step, +u: Fl.State, +e: {Fl.State.run(m, bs, s) == Fl.Step.next{u} : Fl.Step}) -> {Fl.State.run(1n+m, bs, s) == Fl.State.step(bs, u) : Fl.Step}:
  %K.add.comm(m, 1n) : {Fl.State.run(_, bs, s) == Fl.State.step(bs, u) : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(m, 1n), bs, s), Fl.State.run(1n, bs, Fl.State.run(m, bs, s)), Wf.run.add(m, 1n, bs, s)) : {_ == Fl.State.step(bs, u) : Fl.Step}
  %Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.next{u}, e) : {Fl.State.run(1n, bs, _) == Fl.State.step(bs, u) : Fl.Step}
  Equal.sym(Fl.Step, Fl.State.step(bs, u), Fl.State.run(0n, bs, Fl.State.step(bs, u)), Jt.zero.run(bs, Fl.State.step(bs, u)))

def does.if(+m: Nat, +bs: Bs(), +s: Fl.Step, +u: Fl.State, +d: Ss.Call, +e: {Fl.State.run(m, bs, s) == Fl.Step.next{u} : Fl.Step}, +g: {Ss.Tail.call(u) == Some{d} : Ta.MC()}, h: Either<&2, &2, {Fl.State.step(bs, u) == Fl.Step.wrong{} : Fl.Step}, {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}>) -> Does(bs, s, d):
  match h:
    case Inl{w}:
      Inl{(1n+m, Equal.trans(Fl.Step, Fl.State.run(1n+m, bs, s), Fl.State.step(bs, u), Fl.Step.wrong{}, last.step(m, bs, s, u, e), w))}
    case Inr{w}:
      Inr{(m, (u, (e, (g, Equal.trans(Fl.Step, Fl.State.run(1n+m, bs, s), Fl.State.step(bs, u), Ss.Call.step(bs, d), last.step(m, bs, s, u, e), w)))))}

# what comes to the end of a block does its call
def comes.does(+bs: Bs(), +s: Fl.Step, +d: Ss.Call, h: Comes(bs, s, d)) -> Does(bs, s, d):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+m, Tuple{+u, Tuple{+e, +g}}}}:
      does.if(m, bs, s, u, d, e, g, fine.does(Fl.State.is_fine(u), bs, u, d, {==}, makes(bs, u, d, g)))

# LAW: from the call c the joined blocks come to the end of a block that calls d: then the program comes from c to d, or it is wrong
def the_program_comes_to_the_call(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +e: {Fl.State.run(i, Js.New(~limits, p), Ss.Call.step(Js.New(~limits, p), c)) == Fl.Step.next{u} : Fl.Step}, +g: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) ->
  Does(Js.Raw(p), Ss.Call.step(Js.Raw(p), c), d):
  comes.does(Js.Raw(p), Ss.Call.step(Js.Raw(p), c), d, both(~limits, p, ok, c, d, i, (%Equal.sym(Fl.Step, Fl.State.run(i, Js.New(~limits, p), Ss.Call.step(Js.New(~limits, p), c)), Fl.Step.next{u}, e) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}; g)))

# with the limits of a target, so that the solver sees them
def wasm.call(+p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +e: {Fl.State.run(i, Js.New(~Tune.limits(), p), Ss.Call.step(Js.New(~Tune.limits(), p), c)) == Fl.Step.next{u} : Fl.Step}, +g: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) ->
  Does(Js.Raw(p), Ss.Call.step(Js.Raw(p), c), d):
  the_program_comes_to_the_call(~Tune.limits(), p, ok, c, d, i, u, e, g)

def wasm.same(+p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call) -> Vj.Same(~Tune.limits(), p, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~Tune.limits(), p), c), Ss.Call.step(Js.New(~Tune.limits(), p), c)):
  same.call(~Tune.limits(), p, ok, c)
