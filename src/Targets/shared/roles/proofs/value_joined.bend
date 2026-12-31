# A run of the joined blocks ends as the run of the blocks of the program
# ======================================================================
#
# Select joins and recodes the blocks of a home. The laws of this say that a turn ends in the same way
# (Select/proofs/join_turn.bend, Recode/proofs/turn.bend), and their proofs say it from any two states that belong
# together. Here it is said from a value that comes to frames, and from one state in both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Recode/proofs/end.bend as Re
import ../../../../Compiler/Recode/proofs/run.bend as Rr
import ../../../../Compiler/Recode/proofs/turn.bend as Rt
import ../../../../Compiler/Recode/proofs/twin.bend as Tw
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../../../../Compiler/Select/proofs/join_run.bend as Jr
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_turn.bend as Jt
import ../../../../Compiler/Select/proofs/join_turns.bend as Ju
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/walk_wrong.bend as Wr
import ../../../Wasm/tuning.bend as Tune
import ./more_run.bend as M
import ./value_flow.bend as V

def fails(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# the step s ends the run
def Is.end(+s: Fl.Step) -> Data:
  {Rf.is_next(s) == False{} : Bool}

# the run from s ends with e
def Ended(+bs: M.Bs(), +s: Fl.Step, +e: Fl.Step) -> Data:
  A.Ex(Nat, n => V.Eq(Fl.State.run(n, bs, s), e))

def Wrong(+bs: M.Bs(), +s: Fl.Step) -> Data:
  Ended(bs, s, Fl.Step.wrong{})

def Else(+bs: M.Bs(), +s: Fl.Step, +cs: M.Bs(), +t: Fl.Step, +e: Fl.Step) -> Data:
  Either<&2, &2, Wrong(bs, s), Ended(cs, t, e)>

# after at least n steps both runs are in like steps
def Like(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +n: Nat) -> Data:
  Either<&2, &2, Wrong(bs, s), Sigma<&2, &2, Nat, +a => A.Ex(Nat, b => Js.Ends(Fl.State.run(Nat.add(n, a), bs, s), Fl.State.run(Nat.add(n, b), cs, t)))>>

def Likes(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step) -> Type:
  @+n: Nat -> Like(bs, cs, s, t, n)

# Ends
# ----

def stays(+n: Nat, +k: Nat, +bs: M.Bs(), +s: Fl.Step, +e: Fl.Step, +i: Is.end(e), +h: V.Eq(Fl.State.run(n, bs, s), e)) -> V.Eq(Fl.State.run(Nat.add(n, k), bs, s), e):
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, k), bs, s), Fl.State.run(n, bs, s), e, Rf.run.stays(n, k, bs, s, (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), e, h) : Is.end(_); i)), h)

# one run has one end
def one(+bs: M.Bs(), +s: Fl.Step, +e: Fl.Step, +g: Fl.Step, +i: Is.end(e), +j: Is.end(g), h: Ended(bs, s, e), k: Ended(bs, s, g)) -> V.Eq(e, g):
  (+n, p) = h
  (+m, q) = k
  Equal.trans(Fl.Step, e, Fl.State.run(Nat.add(n, m), bs, s), g, Equal.sym(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), e, stays(n, m, bs, s, e, i, p)),
    (%K.add.comm(m, n) : V.Eq(Fl.State.run(_, bs, s), g); stays(m, n, bs, s, g, j, q)))

def back.of(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +n: Nat, +e: Fl.Step, +i: Is.end(e), +h: V.Eq(Fl.State.run(n, cs, t), e), l: Like(bs, cs, s, t, n)) -> Else(bs, s, bs, s, e):
  match l:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+a, Tuple{+b, d}}}:
      +r = {Fl.State.run(Nat.add(n, a), bs, s) : Fl.Step}
      Inr{(Nat.add(n, a), Equal.sym(Fl.Step, e, r, Ju.ends.eq(e, r, Ju.ends.sym(r, e, (%stays(n, b, cs, t, e, i, h) : Js.Ends(r, _); d)), i)))}

# the joined run ended: so did the run
def back(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), l: Likes(bs, cs, s, t), h: Ended(cs, t, e)) -> Else(bs, s, bs, s, e):
  (+n, +p) = h
  back.of(bs, cs, s, t, n, e, i, p, l(n))

def on.of(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +n: Nat, +e: Fl.Step, +i: Is.end(e), +h: V.Eq(Fl.State.run(n, bs, s), e), l: Like(bs, cs, s, t, n)) -> Either<&2, &2, Wrong(bs, s), Ended(cs, t, e)>:
  match l:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+a, Tuple{+b, d}}}:
      +r = {Fl.State.run(Nat.add(n, b), cs, t) : Fl.Step}
      Inr{(Nat.add(n, b), Equal.sym(Fl.Step, e, r, Ju.ends.eq(e, r, (%stays(n, a, bs, s, e, i, h) : Js.Ends(_, r); d), i)))}

# the run ended: so does the joined run
def on(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), l: Likes(bs, cs, s, t), h: Ended(bs, s, e)) -> Either<&2, &2, Wrong(bs, s), Ended(cs, t, e)>:
  (+n, +p) = h
  on.of(bs, cs, s, t, n, e, i, p, l(n))

# What Select does to a program
# -----------------------------

def join.like(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat, +s: Fl.Step, +t: Fl.Step, g: Jt.Goal(~limits, p, n, s, t)) -> Like(Js.Raw(p), Js.Mid(~limits, p), s, t, n):
  match g:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+a, Tuple{+b, Tuple{d, _}}}}:
      Inr{(a, (b, d))}

def code.like(+p: Tw.Twin, +n: Nat, +s: Fl.Step, +t: Fl.Step, g: Rt.Goal(p, n, s, t)) -> Like(Tw.Raw(p), Tw.Mid(p), s, t, n):
  match g:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+a, Tuple{+b, Tuple{d, _}}}}:
      Inr{(a, (b, d))}

def twin.ok(~limits: Cfg.Limits, +p: Fs.Prog) -> Tw.Ok(Ju.Twin(~limits, p)):
  Be.each(Js.Mid(~limits, p), Js.New(~limits, p), Sl.Join.room(), Be.all(Js.Prog.mid(~limits, p)))

# the runs of p from s, and of what Select compiles from t, go through the joined one from u
def Same(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step) -> Type:
  Sigma<Likes(Js.Raw(p), Js.Mid(~limits, p), s, u), _ => Likes(Js.Mid(~limits, p), Js.New(~limits, p), u, t)>

def either.wrong(+bs: M.Bs(), +s: Fl.Step, +cs: M.Bs(), +t: Fl.Step, +e: Fl.Step, h: Else(bs, s, bs, s, Fl.Step.wrong{})) -> Else(bs, s, cs, t, e):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inl{x}

def two.back(+bs: M.Bs(), +ms: M.Bs(), +s: Fl.Step, +u: Fl.Step, +e: Fl.Step, +i: Is.end(e), l: Likes(bs, ms, s, u), h: Else(ms, u, ms, u, e)) -> Else(bs, s, bs, s, e):
  match h:
    case Inl{w}:
      either.wrong(bs, s, bs, s, e, back(bs, ms, s, u, Fl.Step.wrong{}, {==}, l, w))
    case Inr{w}:
      back(bs, ms, s, u, e, i, l, w)

# what Select compiles ended with e: so did p, when it is not wrong
def new.raw(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), z: Same(~limits, p, s, u, t), h: Ended(Js.New(~limits, p), t, e)) -> Else(Js.Raw(p), s, Js.Raw(p), s, e):
  (l, k) = z
  two.back(Js.Raw(p), Js.Mid(~limits, p), s, u, e, i, l, back(Js.Mid(~limits, p), Js.New(~limits, p), u, t, e, i, k, h))

# the joined run is wrong and has the end e
def one.wrong(-G: Type, +ms: M.Bs(), +u: Fl.Step, +e: Fl.Step, +i: Is.end(e), +r: {fails(e) == False{} : Bool}, h: Ended(ms, u, e), w: Wrong(ms, u)) -> G:
  K.ft(G, (%one(ms, u, e, Fl.Step.wrong{}, i, {==}, h, w) : {fails(_) == False{} : Bool}; r))

def not.wrong(+ms: M.Bs(), +u: Fl.Step, +cs: M.Bs(), +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), +r: {fails(e) == False{} : Bool}, h: Ended(ms, u, e), k: Else(ms, u, cs, t, e)) -> Ended(cs, t, e):
  match k:
    case Inl{w}:
      one.wrong(Ended(cs, t, e), ms, u, e, i, r, h, w)
    case Inr{x}:
      x

def both.on(+ms: M.Bs(), +u: Fl.Step, +cs: M.Bs(), +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), +r: {fails(e) == False{} : Bool}, k: Likes(ms, cs, u, t), +h: Ended(ms, u, e)) -> Ended(cs, t, e):
  not.wrong(ms, u, cs, t, e, i, r, h, on(ms, cs, u, t, e, i, k, h))

# p ended with e, which is not wrong: so does what Select compiles
def raw.new(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), +r: {fails(e) == False{} : Bool}, z: Same(~limits, p, s, u, t), +h: Ended(Js.Raw(p), s, e)) -> Ended(Js.New(~limits, p), t, e):
  (l, k) = z
  both.on(Js.Mid(~limits, p), u, Js.New(~limits, p), t, e, i, r, k, both.on(Js.Raw(p), s, Js.Mid(~limits, p), u, e, i, r, l, h))

# from one state
def same.at(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step) -> Same(~limits, p, s, s, s):
  (+n => join.like(~limits, p, n, s, s, Jt.goes(~limits, n, p, ok, s, s, Inl{{==}})), +n => code.like(Ju.Twin(~limits, p), n, s, s, Rt.goes(n, Ju.Twin(~limits, p), twin.ok(~limits, p), s, s, Inl{{==}})))

# from a value that comes to frames
def same.ret(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +fs: Ac.Fs()) -> Same(~limits, p, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs)):
  (+n => join.like(~limits, p, n, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Jt.goes(~limits, n, p, ok, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Je.ret(~limits, fs, p, ok, v))),
    +n => code.like(Ju.Twin(~limits, p), n, Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs), Rt.goes(n, Ju.Twin(~limits, p), twin.ok(~limits, p), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs), Re.ret(fs, Ju.Twin(~limits, p), twin.ok(~limits, p), v))))

# with the limits of a target, so that the solver sees them
def wasm.new.raw(+p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), z: Same(~Tune.limits(), p, s, u, t), h: Ended(Js.New(~Tune.limits(), p), t, e)) -> Else(Js.Raw(p), s, Js.Raw(p), s, e):
  new.raw(~Tune.limits(), p, s, u, t, e, i, z, h)

def wasm.raw.new(+p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, +e: Fl.Step, +i: Is.end(e), +r: {fails(e) == False{} : Bool}, z: Same(~Tune.limits(), p, s, u, t), +h: Ended(Js.Raw(p), s, e)) -> Ended(Js.New(~Tune.limits(), p), t, e):
  raw.new(~Tune.limits(), p, s, u, t, e, i, r, z, h)

def wasm.at(+p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step) -> Same(~Tune.limits(), p, s, s, s):
  same.at(~Tune.limits(), p, ok, s)

def wasm.ret(+p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +fs: Ac.Fs()) -> Same(~Tune.limits(), p, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~Tune.limits(), p), v, fs), Fl.Step.ret(Js.New(~Tune.limits(), p), v, fs)):
  same.ret(~Tune.limits(), p, ok, v, fs)
