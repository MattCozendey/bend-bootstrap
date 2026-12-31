# One number of steps for the blocks that Select compiles
# =======================================================
#
# When a run of the program p ends after n steps, the run of its joined and recoded blocks from the same state ends after Few steps, a number that only n
# and the sizes of the blocks give. FACT new: so one number is enough for all values and frames.
#
# Both runs go from place to place (Seg of join_run.bend and of Recode/proofs/run.bend). The old one takes a step or more from one to the next, and the new one makes no
# call before the next one (Meet), so it takes at most as many steps as the largest code has instructions (code_size.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Recode/proofs/run.bend as Rr
import ../../../../Compiler/Recode/proofs/turn.bend as Rt
import ../../../../Compiler/Recode/proofs/twin.bend as Tw
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_run.bend as Jr
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/join_turn.bend as Jt
import ../../../../Compiler/Select/proofs/join_turns.bend as Ju
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/walk_wrong.bend as Wr
import ../../../Wasm/tuning.bend as Tune
import ./code_size.bend as Z
import ./more_run.bend as M
import ./value_joined.bend as Vj

# n places, each after at most 2 + m steps
def Steps(+m: Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(2n+m, Steps(m, p))

# after n steps the run from s is at the end e
def At(+n: Nat, +bs: Z.Bs(), +s: Fl.Step, +e: Fl.Step) -> Data:
  {Fl.State.run(n, bs, s) == e : Fl.Step}

def Is.good(+e: Fl.Step) -> Data:
  K.P2(Z.Over(e), M.F(Vj.fails(e)))

# Numbers of steps
# ----------------

def less(+a: Nat, +b: Nat, +bs: Z.Bs(), +t: Fl.Step, +l: Z.Le(a, b), +o: Z.Over(Fl.State.run(a, bs, t))) -> Z.Over(Fl.State.run(b, bs, t)):
  %K.le.sub(a, b, l) : Z.Over(Fl.State.run(_, bs, t))
  %Equal.sym(Fl.Step, Fl.State.run(Nat.add(a, Nat.sub(b, a)), bs, t), Fl.State.run(a, bs, t), Rf.run.stays(a, Nat.sub(b, a), bs, t, o)) : Z.Over(_)
  o

def end.over(-n: Nat, -bs: Z.Bs(), -s: Fl.Step, -e: Fl.Step, h: At(n, bs, s, e), o: Z.Over(e)) -> Z.Over(Fl.State.run(n, bs, s)):
  %Equal.sym(Fl.Step, Fl.State.run(n, bs, s), e, h) : Z.Over(_)
  o

# from a later place the run comes to the same end, one step sooner
def later(+n: Nat, +i: Nat, +bs: Z.Bs(), +s: Fl.Step, +e: Fl.Step, +o: Z.Over(e), +h: At(1n+n, bs, s, e)) -> At(n, bs, Fl.State.run(1n+i, bs, s), e):
  %Rf.run.add(1n+i, n, bs, s) : {_ == e : Fl.Step}
  %K.add.comm(n, i) : {Fl.State.run(1n+_, bs, s) == e : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(1n+n, i), bs, s), Fl.State.run(1n+n, bs, s), e, Rf.run.stays(1n+n, i, bs, s, end.over(1n+n, bs, s, e, h, o)), h)

def soon.all(+m: Nat, +j: Nat, +k: Nat, +cs: Z.Bs(), +t: Fl.Step, h: Z.Soon(m, j, cs, t), +o: Z.Over(Fl.State.run(k, cs, Fl.State.run(1n+j, cs, t)))) -> Z.Over(Fl.State.run(Nat.add(2n+m, k), cs, t)):
  match h:
    case Inl{+l}:
      less(Nat.add(1n+j, k), Nat.add(2n+m, k), cs, t, (%K.add.comm(k, 1n+j) : Z.Le(_, Nat.add(2n+m, k)); %K.add.comm(k, 2n+m) : Z.Le(Nat.add(k, 1n+j), _); K.le.mono(k, 1n+j, 2n+m, l)),
        (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(1n+j, k), cs, t), Fl.State.run(k, cs, Fl.State.run(1n+j, cs, t)), Rf.run.add(1n+j, k, cs, t)) : Z.Over(_); o))
    case Inr{+u}:
      less(1n+m, Nat.add(2n+m, k), cs, t, K.le.trans(1n+m, 2n+m, Nat.add(2n+m, k), Z.le.up(1n+m), K.le.add(2n+m, k)), u)

# a run with a good end is not wrong
def not.wrong(-G: Type, +n: Nat, +bs: Z.Bs(), +s: Fl.Step, +e: Fl.Step, +g: Is.good(e), +h: At(n, bs, s, e), w: Wr.Wrong(bs, s)) -> G:
  (+o, f) = g
  (+m, +q) = w
  K.ft(G, (%Equal.trans(Fl.Step, e, Fl.State.run(m, bs, s), Fl.Step.wrong{}, Equal.trans(Fl.Step, e, Fl.State.run(n, bs, s), Fl.State.run(m, bs, s), Equal.sym(Fl.Step, Fl.State.run(n, bs, s), e, h),
    Rf.run.same(n, m, bs, s, end.over(n, bs, s, e, h, o), end.over(m, bs, s, Fl.Step.wrong{}, q, {==}))), q) : M.F(Vj.fails(_)); f))

# From place to place
# -------------------

# what one Seg gives: R says that two steps belong together
def Next(-R: @-s: Fl.Step -> @-t: Fl.Step -> Data, +bs: Z.Bs(), +cs: Z.Bs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  A.Ex(Nat, i => A.Ex(Nat, j => K.P2(R(Fl.State.run(1n+i, bs, s), Fl.State.run(1n+j, cs, t)), Ta.Quiet(j, cs, t))))

def next(-R: @-s: Fl.Step -> @-t: Fl.Step -> Data, +m: Nat, +n: Nat, +bs: Z.Bs(), +cs: Z.Bs(), +w: Z.Whole(cs, m), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), +f: Z.Fits(t, m), +h: At(1n+n, bs, s, e), k: Next(R, bs, cs, s, t),
  ih: @+s1: Fl.Step -> @+t1: Fl.Step -> R(s1, t1) -> Z.Fits(t1, m) -> At(n, bs, s1, e) -> Z.Over(Fl.State.run(Steps(m, n), cs, t1))) -> Z.Over(Fl.State.run(Steps(m, 1n+n), cs, t)):
  (o, _) = g
  (+i, (+j, (r, q))) = k
  soon.all(m, j, Steps(m, n), cs, t, Z.quiet(j, m, cs, t, q, f), ih(Fl.State.run(1n+i, bs, s))(Fl.State.run(1n+j, cs, t))(r)(Z.run.fits(1n+j, cs, m, w, t, f))(later(n, i, bs, s, e, o, h)))

def alike.over(s: Fl.Step, t: Fl.Step, h: Js.Ends(s, t), o: Z.Over(s)) -> Z.Over(t):
  match s t:
    case Fl.Step.next{+u} +t0:
      K.ft(Z.Over(t0), o)
    case Fl.Step.done{_} Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}
    case Fl.Step.done{_} Fl.Step.next{+u}:
      Empty.absurd(Z.Over(Fl.Step.next{u}), h)
    case Fl.Step.done{_} Fl.Step.stuck{}:
      {==}
    case Fl.Step.done{_} Fl.Step.wrong{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.next{+u}:
      Empty.absurd(Z.Over(Fl.Step.next{u}), h)
    case Fl.Step.stuck{} Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      {==}
    case Fl.Step.wrong{} Fl.Step.next{+u}:
      Empty.absurd(Z.Over(Fl.Step.next{u}), h)
    case Fl.Step.wrong{} Fl.Step.done{_}:
      {==}
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      {==}

# no step is left: the old run is at its end, and so is the new one
def zero(+bs: Z.Bs(), +cs: Z.Bs(), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), h: At(0n, bs, s, e), a: Js.Ends(s, t)) -> Z.Over(Fl.State.run(0n, cs, t)):
  (o, _) = g
  Z.over.stays(0n, cs, t, alike.over(s, t, a, (%Equal.sym(Fl.Step, s, e, Equal.trans(Fl.Step, s, Fl.State.run(0n, bs, s), e, Jt.zero.run(bs, s), h)) : Z.Over(_); o)))

# The joined blocks
# -----------------

def join.next(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat, +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), +h: At(n, Js.Raw(p), s, e), k: Jr.Seg(~limits, p, s, t)) -> Next(s1 => t1 => Jr.R(~limits, p, s1, t1), Js.Raw(p), Js.Mid(~limits, p), s, t):
  match k:
    case Inl{w}:
      not.wrong(Next(s1 => t1 => Jr.R(~limits, p, s1, t1), Js.Raw(p), Js.Mid(~limits, p), s, t), n, Js.Raw(p), s, e, g, h, w)
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{_, Tuple{q, _}}}}}}:
      (i, (j, (r, q)))

def join.ends(~limits: Cfg.Limits, n: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +m: Nat, +w: Z.Whole(Js.Mid(~limits, p), m), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), +r: Jr.R(~limits, p, s, t), +f: Z.Fits(t, m), +h: At(n, Js.Raw(p), s, e)) ->
  Z.Over(Fl.State.run(Steps(m, n), Js.Mid(~limits, p), t)):
  match n:
    case 0n:
      zero(Js.Raw(p), Js.Mid(~limits, p), s, t, e, g, h, Jt.ends(~limits, p, s, t, r))
    case 1n+(+q):
      next(s1 => t1 => Jr.R(~limits, p, s1, t1), m, q, Js.Raw(p), Js.Mid(~limits, p), w, s, t, e, g, f, h, join.next(~limits, p, 1n+q, s, t, e, g, h, Jt.stretch(~limits, p, ok, s, t, r)),
        +s1 => +t1 => r1 => f1 => h1 => join.ends(~limits, q, p, ok, m, w, s1, t1, e, g, r1, f1, h1))

# The recoded blocks
# ------------------

def code.next(+p: Tw.Twin, +n: Nat, +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), +h: At(n, Tw.Raw(p), s, e), k: Rr.Seg(p, s, t)) -> Next(s1 => t1 => Rr.R(p, s1, t1), Tw.Raw(p), Tw.Mid(p), s, t):
  match k:
    case Inl{w}:
      not.wrong(Next(s1 => t1 => Rr.R(p, s1, t1), Tw.Raw(p), Tw.Mid(p), s, t), n, Tw.Raw(p), s, e, g, h, w)
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{_, Tuple{q, _}}}}}}:
      (i, (j, (r, q)))

def code.ends(n: Nat, +p: Tw.Twin, +ok: Tw.Ok(p), +m: Nat, +w: Z.Whole(Tw.Mid(p), m), +s: Fl.Step, +t: Fl.Step, +e: Fl.Step, +g: Is.good(e), +r: Rr.R(p, s, t), +f: Z.Fits(t, m), +h: At(n, Tw.Raw(p), s, e)) ->
  Z.Over(Fl.State.run(Steps(m, n), Tw.Mid(p), t)):
  match n:
    case 0n:
      zero(Tw.Raw(p), Tw.Mid(p), s, t, e, g, h, Rt.ends(p, s, t, r))
    case 1n+(+q):
      next(s1 => t1 => Rr.R(p, s1, t1), m, q, Tw.Raw(p), Tw.Mid(p), w, s, t, e, g, f, h, code.next(p, 1n+q, s, t, e, g, h, Rt.stretch(p, ok, s, t, r)), +s1 => +t1 => r1 => f1 => h1 => code.ends(q, p, ok, m, w, s1, t1, e, g, r1, f1, h1))

# Both
# ----

# a run that ended has the end that such runs have
def the.end(+n: Nat, +bs: Z.Bs(), +t: Fl.Step, +e: Fl.Step, +o: Z.Over(e), +a: Z.Over(Fl.State.run(n, bs, t)), h: Vj.Ended(bs, t, e)) -> At(n, bs, t, e):
  (+k, +q) = h
  Equal.trans(Fl.Step, Fl.State.run(n, bs, t), Fl.State.run(k, bs, t), e, Rf.run.same(n, k, bs, t, a, end.over(k, bs, t, e, q, o)), q)

# as many instructions as all blocks of the program have, of the joined one, and of what Select compiles
def Room(~limits: Cfg.Limits, +p: Fs.Prog) -> Nat:
  Nat.add(Z.Blocks.size(Js.Raw(p)), Nat.add(Z.Blocks.size(Js.Mid(~limits, p)), Z.Blocks.size(Js.New(~limits, p))))

def Few(~limits: Cfg.Limits, +p: Fs.Prog, +n: Nat) -> Nat:
  Steps(Room(~limits, p), Steps(Room(~limits, p), n))

def room.mid(~limits: Cfg.Limits, +p: Fs.Prog) -> Z.Whole(Js.Mid(~limits, p), Room(~limits, p)):
  +a = Z.Blocks.size(Js.Raw(p))
  +b = Z.Blocks.size(Js.Mid(~limits, p))
  +c = Z.Blocks.size(Js.New(~limits, p))
  K.le.trans(b, Nat.add(b, c), Nat.add(a, Nat.add(b, c)), K.le.add(b, c), K.le.right(a, Nat.add(b, c)))

def room.new(~limits: Cfg.Limits, +p: Fs.Prog) -> Z.Whole(Js.New(~limits, p), Room(~limits, p)):
  +a = Z.Blocks.size(Js.Raw(p))
  +b = Z.Blocks.size(Js.Mid(~limits, p))
  +c = Z.Blocks.size(Js.New(~limits, p))
  K.le.trans(c, Nat.add(b, c), Nat.add(a, Nat.add(b, c)), K.le.right(b, c), K.le.right(a, Nat.add(b, c)))

def first(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, h: Vj.Same(~limits, p, s, u, t)) -> Vj.Likes(Js.Raw(p), Js.Mid(~limits, p), s, u):
  (a, _) = h
  a

def second(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, h: Vj.Same(~limits, p, s, u, t)) -> Vj.Likes(Js.Mid(~limits, p), Js.New(~limits, p), u, t):
  (_, b) = h
  b

def mid(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +e: Fl.Step, +g: Is.good(e), +n: Nat, +f: Z.Fits(s, Room(~limits, p)), +h: At(n, Js.Raw(p), s, e)) -> At(Steps(Room(~limits, p), n), Js.Mid(~limits, p), s, e):
  (+o, +z) = g
  the.end(Steps(Room(~limits, p), n), Js.Mid(~limits, p), s, e, o, join.ends(~limits, n, p, ok, Room(~limits, p), room.mid(~limits, p), s, s, e, g, Inl{{==}}, f, h),
    Vj.both.on(Js.Raw(p), s, Js.Mid(~limits, p), s, e, o, z, first(~limits, p, s, s, s, Vj.same.at(~limits, p, ok, s)), (n, h)))

def new.of(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +e: Fl.Step, +g: Is.good(e), +k: Nat, +f: Z.Fits(s, Room(~limits, p)), +h: At(k, Js.Mid(~limits, p), s, e)) -> At(Steps(Room(~limits, p), k), Js.New(~limits, p), s, e):
  (+o, +z) = g
  the.end(Steps(Room(~limits, p), k), Js.New(~limits, p), s, e, o, code.ends(k, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p), Room(~limits, p), room.new(~limits, p), s, s, e, g, Inl{{==}}, f, h),
    Vj.both.on(Js.Mid(~limits, p), s, Js.New(~limits, p), s, e, o, z, second(~limits, p, s, s, s, Vj.same.at(~limits, p, ok, s)), (k, h)))

# FACT: p comes from s to the end e, which is not wrong, in n steps: what Select compiles comes there in Few steps
def new(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +e: Fl.Step, +g: Is.good(e), +n: Nat, +f: Z.Fits(s, Room(~limits, p)), +h: At(n, Js.Raw(p), s, e)) -> At(Few(~limits, p, n), Js.New(~limits, p), s, e):
  new.of(~limits, p, ok, s, e, g, Steps(Room(~limits, p), n), f, mid(~limits, p, ok, s, e, g, n, f, h))

# with the limits of a target, so that the solver sees it
def new.wasm(+p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +e: Fl.Step, +g: Is.good(e), +n: Nat, +f: Z.Fits(s, Room(~Tune.limits(), p)), +h: At(n, Js.Raw(p), s, e)) -> At(Few(~Tune.limits(), p, n), Js.New(~Tune.limits(), p), s, e):
  new(~Tune.limits(), p, ok, s, e, g, n, f, h)
