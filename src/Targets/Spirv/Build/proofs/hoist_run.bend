# frames in time: a run
# =====================
#
# H.Turns.follow, by induction on the steps of p.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./hoist_step.bend as S
import ./hoist_push.bend as Pu
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def Frs() -> Data:
  List<&2, Fl.Frame>

def Vm() -> Data:
  Maybe<&2, Fl.Val>

def O(+st: Bls(), +ps: Pts()) -> Bls():
  S.O(st, ps)

def N(+st: Bls(), +ps: Pts()) -> Bls():
  S.N(st, ps)

def X(+st: Bls(), +ps: Pts(), fs: Frs()) -> Frs():
  S.X(st, ps, fs)

def W(+st: Bls(), +ps: Pts(), fs: Frs()) -> Nat:
  S.W(st, ps, fs)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

def SR(+st: Bls(), +ps: Pts(), +fs: Frs(), a: Fl.Step, b: Fl.Step) -> Data:
  S.SR(st, ps, fs, a, b)

def At(ps: Pts(), +f: Nt.Fn) -> Hm():
  H.Parts.at(ps, f)

# Where a run is
# --------------

def Le(a: Nat, b: Nat) -> Data:
  Tr(Nat.is_le(a, b))

def Place(+st: Bls(), +ps: Pts(), +w: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Either<&2, &2, K.P2({S.W(st, ps, H.State.frames(s)) == w : Nat}, S.Same(st, ps, s, u)), S.Late(st, ps, w, s, u)>

# r: what p gives in n steps from s. The hoisted program starts at u, with w frames more
def Res(+st: Bls(), +ps: Pts(), +w: Nat, +n: Nat, +s: Fl.State, +u: Fl.State, r: Fl.Step) -> Data:
  match r:
    case Fl.Step.done{+v}:
      Sigma<&2, &2, Nat, +m => K.P2({Fl.State.run(m, N(st, ps), Fl.Step.next{u}) == Fl.Step.done{v} : Fl.Step}, Le(Nat.add(m, w), n))>
    case Fl.Step.stuck{}:
      Sigma<&2, &2, Nat, +m => K.P2({Fl.State.run(m, N(st, ps), Fl.Step.next{u}) == Fl.Step.stuck{} : Fl.Step}, Le(m, Nat.double(n)))>
    case Fl.Step.wrong{}:
      Sigma<&2, &2, Nat, +m => K.P2({Fl.State.run(m, N(st, ps), Fl.Step.next{u}) == Fl.Step.wrong{} : Fl.Step}, Le(m, Nat.double(n)))>
    case Fl.Step.next{_}:
      Sigma<&2, &2, Bool, +z => Sigma<&2, &2, Fl.State, +s1 => Sigma<&2, &2, Fl.State, +u1 => Sigma<&2, &2, Nat, +m => K.P2(K.P2({Fl.State.run(Nat.add(H.Hoist.late(z), n), O(st, ps), Fl.Step.next{s}) == Fl.Step.next{s1} : Fl.Step},
        {Fl.State.run(m, N(st, ps), Fl.Step.next{u}) == Fl.Step.next{u1} : Fl.Step}), K.P2({Nat.add(m, w) == Nat.add(S.W(st, ps, H.State.frames(s1)), Nat.add(H.Hoist.late(z), n)) : Nat}, S.Same(st, ps, s1, u1)))>>>>

# One step of p, k steps of the hoisted program
# ---------------------------------------------

def on(+st: Bls(), +ps: Pts(), +k: Nat, +m: Nat, +u: Fl.State, +u1: Fl.State, +a: Fl.Step, e: {Fl.State.run(k, N(st, ps), Fl.Step.next{u}) == Fl.Step.next{u1} : Fl.Step}, h: {Fl.State.run(m, N(st, ps), Fl.Step.next{u1}) == a : Fl.Step}) -> {Fl.State.run(Nat.add(k, m), N(st, ps), Fl.Step.next{u}) == a : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(k, m), N(st, ps), Fl.Step.next{u}), Fl.State.run(m, N(st, ps), Fl.State.run(k, N(st, ps), Fl.Step.next{u})), a, Rf.run.add(k, m, N(st, ps), Fl.Step.next{u}),
    (%Equal.sym(Fl.Step, Fl.State.run(k, N(st, ps), Fl.Step.next{u}), Fl.Step.next{u1}, e) : {Fl.State.run(m, N(st, ps), _) == a : Fl.Step}; h))

def sum(+k: Nat, +m: Nat, +w: Nat, +w1: Nat, e: {Nat.add(k, w) == 1n+w1 : Nat}) -> {Nat.add(Nat.add(k, m), w) == 1n+Nat.add(m, w1) : Nat}:
  K.trans4(Nat, Nat.add(Nat.add(k, m), w), Nat.add(Nat.add(m, k), w), Nat.add(m, Nat.add(k, w)), Nat.add(m, 1n+w1), 1n+Nat.add(m, w1),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(k, m), Nat.add(m, k), K.add.comm(k, m)), K.add.assoc(m, k, w), Equal.cong(Nat, Nat, z => Nat.add(m, z), Nat.add(k, w), 1n+w1, e), K.add.succ(m, w1))

def le.two(k: Nat, +m: Nat, +d: Nat, +h: Le(k, 2n), +l: Le(m, d)) -> Le(Nat.add(k, m), 2n+d):
  match k:
    case 0n:
      K.le.succ(m, 1n+d, K.le.succ(m, d, l))
    case 1n:
      K.le.succ(m, d, l)
    case 2n:
      l
    case 3n+(+p):
      K.ff(Le(Nat.add(3n+p, m), 2n+d), h)

def lift(r: Fl.Step, +st: Bls(), +ps: Pts(), +k: Nat, +w: Nat, +w1: Nat, +n: Nat, +s: Fl.State, +s1: Fl.State, +u: Fl.State, +u1: Fl.State, +e: {Nat.add(k, w) == 1n+w1 : Nat}, +two: Le(k, 2n), +so: {Fl.State.step(O(st, ps), s) == Fl.Step.next{s1} : Fl.Step},
  +sn: {Fl.State.run(k, N(st, ps), Fl.Step.next{u}) == Fl.Step.next{u1} : Fl.Step}, h: Res(st, ps, w1, n, s1, u1, r)) -> Res(st, ps, w, 1n+n, s, u, r):
  match r h:
    case Fl.Step.done{+v} Tuple{+m, Tuple{a, l}}:
      (Nat.add(k, m), (on(st, ps, k, m, u, u1, Fl.Step.done{v}, sn, a), (%Equal.sym(Nat, Nat.add(Nat.add(k, m), w), 1n+Nat.add(m, w1), sum(k, m, w, w1, e)) : Le(_, 1n+n); l)))
    case Fl.Step.stuck{} Tuple{+m, Tuple{a, l}}:
      (Nat.add(k, m), (on(st, ps, k, m, u, u1, Fl.Step.stuck{}, sn, a), le.two(k, m, Nat.double(n), two, l)))
    case Fl.Step.wrong{} Tuple{+m, Tuple{a, l}}:
      (Nat.add(k, m), (on(st, ps, k, m, u, u1, Fl.Step.wrong{}, sn, a), le.two(k, m, Nat.double(n), two, l)))
    case Fl.Step.next{+q} Tuple{+z, Tuple{+s2, Tuple{+u2, Tuple{+m, Tuple{Tuple{a, b}, Tuple{c, d}}}}}}:
      +i = H.Hoist.late(z)
      (z, (s2, (u2, (Nat.add(k, m), (((%Equal.sym(Nat, Nat.add(i, 1n+n), 1n+Nat.add(i, n), K.add.succ(i, n)) : {Fl.State.run(_, O(st, ps), Fl.Step.next{s}) == Fl.Step.next{s2} : Fl.Step};
          (%Equal.sym(Fl.Step, Fl.State.step(O(st, ps), s), Fl.Step.next{s1}, so) : {Fl.State.run(Nat.add(i, n), O(st, ps), _) == Fl.Step.next{s2} : Fl.Step}; a)), on(st, ps, k, m, u, u1, Fl.Step.next{u2}, sn, b)),
        (K.trans4(Nat, Nat.add(Nat.add(k, m), w), 1n+Nat.add(m, w1), 1n+Nat.add(S.W(st, ps, H.State.frames(s2)), Nat.add(i, n)), Nat.add(S.W(st, ps, H.State.frames(s2)), 1n+Nat.add(i, n)), Nat.add(S.W(st, ps, H.State.frames(s2)), Nat.add(i, 1n+n)),
          sum(k, m, w, w1, e), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(m, w1), Nat.add(S.W(st, ps, H.State.frames(s2)), Nat.add(i, n)), c),
          Equal.sym(Nat, Nat.add(S.W(st, ps, H.State.frames(s2)), 1n+Nat.add(i, n)), 1n+Nat.add(S.W(st, ps, H.State.frames(s2)), Nat.add(i, n)), K.add.succ(S.W(st, ps, H.State.frames(s2)), Nat.add(i, n))),
          Equal.cong(Nat, Nat, y => Nat.add(S.W(st, ps, H.State.frames(s2)), y), 1n+Nat.add(i, n), Nat.add(i, 1n+n), Equal.sym(Nat, Nat.add(i, 1n+n), 1n+Nat.add(i, n), K.add.succ(i, n)))), d))))))

# after one step more of p, from the state s1
def Next(+st: Bls(), +ps: Pts(), +n: Nat) -> Type:
  @+w: Nat -> @+s: Fl.State -> @+u: Fl.State -> @r: Place(st, ps, w, s, u) -> Res(st, ps, w, n, s, u, Fl.State.run(n, O(st, ps), Fl.Step.next{s}))

def then(+st: Bls(), +ps: Pts(), +n: Nat, +k: Nat, +w: Nat, +w1: Nat, +s: Fl.State, +s1: Fl.State, +u: Fl.State, +u1: Fl.State, +e: {Nat.add(k, w) == 1n+w1 : Nat}, +two: Le(k, 2n), +so: {Fl.State.step(O(st, ps), s) == Fl.Step.next{s1} : Fl.Step},
  +sn: {Fl.State.run(k, N(st, ps), Fl.Step.next{u}) == Fl.Step.next{u1} : Fl.Step}, r: Place(st, ps, w1, s1, u1), ih: Next(st, ps, n)) -> Res(st, ps, w, 1n+n, s, u, Fl.State.run(n, O(st, ps), Fl.State.step(O(st, ps), s))):
  %Equal.sym(Fl.Step, Fl.State.step(O(st, ps), s), Fl.Step.next{s1}, so) : Res(st, ps, w, 1n+n, s, u, Fl.State.run(n, O(st, ps), _))
  lift(Fl.State.run(n, O(st, ps), Fl.Step.next{s1}), st, ps, k, w, w1, n, s, s1, u, u1, e, two, so, sn, ih(w1, s1, u1, r))

# an end stays
def stay(+st: Bls(), +ps: Pts(), +n: Nat, +w: Nat, +s: Fl.State, +u: Fl.State, +a: Fl.Step, +i: {Rf.is_next(a) == False{} : Bool}, +so: {Fl.State.step(O(st, ps), s) == a : Fl.Step}, h: Res(st, ps, w, 1n+n, s, u, a)) -> Res(st, ps, w, 1n+n, s, u, Fl.State.run(n, O(st, ps), Fl.State.step(O(st, ps), s))):
  %Equal.sym(Fl.Step, Fl.State.step(O(st, ps), s), a, so) : Res(st, ps, w, 1n+n, s, u, Fl.State.run(n, O(st, ps), _))
  %Equal.sym(Fl.Step, Fl.State.run(n, O(st, ps), a), a, Rf.run.end(n, O(st, ps), a, i)) : Res(st, ps, w, 1n+n, s, u, _)
  h

def Goal(+st: Bls(), +ps: Pts(), +n: Nat, +w: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Res(st, ps, w, 1n+n, s, u, Fl.State.run(n, O(st, ps), Fl.State.step(O(st, ps), s)))

def one(a: Fl.Step, b: Fl.Step, +st: Bls(), +ps: Pts(), +n: Nat, +w: Nat, +s: Fl.State, +u: Fl.State, +so: {Fl.State.step(O(st, ps), s) == a : Fl.Step}, +sn: {Fl.State.step(N(st, ps), u) == b : Fl.Step}, r: S.Rel(st, ps, w, a, b), ih: Next(st, ps, n)) -> Goal(st, ps, n, w, s, u):
  match a b r:
    case Fl.Step.next{+s1} Fl.Step.next{+u1} z:
      then(st, ps, n, 1n, w, w, s, s1, u, u1, {==}, {==}, so, sn, z, ih)
    case Fl.Step.done{+v} Fl.Step.done{+y} Tuple{e, z}:
      stay(st, ps, n, w, s, u, Fl.Step.done{v}, {==}, so, (1n, ((%Equal.sym(Fl.Val, v, y, e) : {Fl.State.step(N(st, ps), u) == Fl.Step.done{_} : Fl.Step}; sn), (%Equal.sym(Nat, w, 0n, z) : Le(1n+_, 1n+n); K.le.of_zero(n)))))
    case Fl.Step.stuck{} Fl.Step.stuck{} _:
      stay(st, ps, n, w, s, u, Fl.Step.stuck{}, {==}, so, (1n, (sn, K.le.of_zero(1n+Nat.double(n)))))
    case Fl.Step.wrong{} Fl.Step.wrong{} _:
      stay(st, ps, n, w, s, u, Fl.Step.wrong{}, {==}, so, (1n, (sn, K.le.of_zero(1n+Nat.double(n)))))
    case Fl.Step.next{+s1} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.next{+s1} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.next{+s1} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)

def two(a: Fl.Step, b: Fl.Step, +st: Bls(), +ps: Pts(), +n: Nat, +w: Nat, +s: Fl.State, +u: Fl.State, +so: {Fl.State.step(O(st, ps), s) == a : Fl.Step}, +sn: {Fl.State.run(1n, N(st, ps), Fl.State.step(N(st, ps), u)) == b : Fl.Step}, r: S.Twice(st, ps, w, a, b), ih: Next(st, ps, n)) -> Goal(st, ps, n, w, s, u):
  match a b r:
    case Fl.Step.next{+s1} Fl.Step.next{+u1} z:
      then(st, ps, n, 2n, w, 1n+w, s, s1, u, u1, {==}, {==}, so, sn, Inl{z}, ih)
    case Fl.Step.wrong{} Fl.Step.wrong{} _:
      stay(st, ps, n, w, s, u, Fl.Step.wrong{}, {==}, so, (2n, (sn, K.le.of_zero(Nat.double(n)))))
    case Fl.Step.next{+s1} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.next{+s1} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.next{+s1} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.done{+v} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.stuck{} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)
    case Fl.Step.wrong{} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, n, w, s, u), z)

def adv(+st: Bls(), +ps: Pts(), +n: Nat, +s: Fl.State, +u: Fl.State, r: Pu.Adv(st, ps, s, u), ih: Next(st, ps, n)) -> Goal(st, ps, n, S.W(st, ps, H.State.frames(s)), s, u):
  match r:
    case Inl{z}:
      one(Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps), u), st, ps, n, S.W(st, ps, H.State.frames(s)), s, u, {==}, {==}, z, ih)
    case Inr{z}:
      two(Fl.State.step(O(st, ps), s), Fl.State.run(1n, N(st, ps), Fl.State.step(N(st, ps), u)), st, ps, n, S.W(st, ps, H.State.frames(s)), s, u, {==}, {==}, z, ih)

def same.adv(s: Fl.State, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +u: Fl.State, r: S.Same(st, ps, s, u)) -> Pu.Adv(st, ps, s, u):
  match s:
    case Fl.State{+c, +e, +fs}:
      (+h, r1) = r
      (+all, r2) = r1
      (+t, r3) = r2
      (g, q) = r3
      (w, o) = g
      %q : Pu.Adv(st, ps, Fl.State{c, e, fs}, _)
      Pu.step(c, st, ps, h, all, t, good, e, fs, w, o)

# The run
# -------

def zero(+st: Bls(), +ps: Pts(), +w: Nat, +s: Fl.State, +u: Fl.State, r: Place(st, ps, w, s, u)) -> Res(st, ps, w, 0n, s, u, Fl.Step.next{s}):
  match r:
    case Inl{Tuple{e, z}}:
      (False{}, (s, (u, (0n, (({==}, {==}), (Equal.trans(Nat, w, S.W(st, ps, H.State.frames(s)), Nat.add(S.W(st, ps, H.State.frames(s)), 0n), Equal.sym(Nat, S.W(st, ps, H.State.frames(s)), w, e), Equal.sym(Nat, Nat.add(S.W(st, ps, H.State.frames(s)), 0n), S.W(st, ps, H.State.frames(s)), K.add.zero(S.W(st, ps, H.State.frames(s))))), z))))))
    case Inr{Tuple{+s2, Tuple{a, Tuple{e, z}}}}:
      +v = S.W(st, ps, H.State.frames(s2))
      (True{}, (s2, (u, (0n, ((a, {==}), (Equal.trans(Nat, w, 1n+v, Nat.add(v, 1n), Equal.sym(Nat, 1n+v, w, e), Equal.sym(Nat, Nat.add(v, 1n), 1n+v, Equal.trans(Nat, Nat.add(v, 1n), 1n+Nat.add(v, 0n), 1n+v, K.add.succ(v, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(v, 0n), v, K.add.zero(v))))), z))))))

def succ(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +n: Nat, +w: Nat, +s: Fl.State, +u: Fl.State, r: Place(st, ps, w, s, u), ih: Next(st, ps, n)) -> Goal(st, ps, n, w, s, u):
  match r:
    case Inl{Tuple{e, z}}:
      %e : Goal(st, ps, n, _, s, u)
      adv(st, ps, n, s, u, same.adv(s, st, ps, good, u, z), ih)
    case Inr{Tuple{+s2, Tuple{a, Tuple{e, z}}}}:
      then(st, ps, n, 0n, w, S.W(st, ps, H.State.frames(s2)), s, s2, u, u, Equal.sym(Nat, 1n+S.W(st, ps, H.State.frames(s2)), w, e), {==}, a, {==}, Inl{({==}, z)}, ih)

def run(n: Nat, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +w: Nat, +s: Fl.State, +u: Fl.State, r: Place(st, ps, w, s, u)) -> Res(st, ps, w, n, s, u, Fl.State.run(n, O(st, ps), Fl.Step.next{s})):
  match n:
    case 0n:
      zero(st, ps, w, s, u, r)
    case 1n+(+p):
      succ(st, ps, good, p, w, s, u, r, +w1 => +s1 => +u1 => r1 => run(p, st, ps, good, w1, s1, u1, r1))

# A turn
# ------

def In() -> Data:
  List<&2, Word(8n)>

def start.same(k: Vm(), +st: Bls(), +ps: Pts(), +i: In()) -> S.Same(st, ps, Fs.Turn.start(k, i), Fs.Turn.start(k, i)):
  match k:
    case None{}:
      (Nt.Home.rt{}, (Nil{}, (Sy.E(), ((Inl{({==}, {==})}, {==}), (%Equal.sym(Fl.Code, C(Fl.Code.jump{Nt.Fn.rt{Fs.Prog.start()}, [Fl.Atom.loc{0n}]}, Sy.E()), Fl.Code.jump{Nt.Fn.rt{Fs.Prog.start()}, [Fl.Atom.loc{0n}]}, Sy.code.empty(Fl.Code.jump{Nt.Fn.rt{Fs.Prog.start()}, [Fl.Atom.loc{0n}]})) :
        {Fl.State{_, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}} == Fs.Turn.start(None{}, i) : Fl.State}; {==})))))
    case Some{+f}:
      (Nt.Home.rt{}, (Nil{}, (Sy.E(), ((Inl{({==}, {==})}, {==}), {==}))))

def more.end(+st: Bls(), +ps: Pts(), +m: Nat, +n: Nat, +u: Fl.State, +a: Fl.Step, +i: {Rf.is_next(a) == False{} : Bool}, +e: {Fl.State.run(m, N(st, ps), Fl.Step.next{u}) == a : Fl.Step}, l: Le(m, n)) -> {Fl.State.run(n, N(st, ps), Fl.Step.next{u}) == a : Fl.Step}:
  %K.le.sub(m, n, l) : {Fl.State.run(_, N(st, ps), Fl.Step.next{u}) == a : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(m, Nat.sub(n, m)), N(st, ps), Fl.Step.next{u}), Fl.State.run(m, N(st, ps), Fl.Step.next{u}), a,
    Rf.run.stays(m, Nat.sub(n, m), N(st, ps), Fl.Step.next{u}, (%Equal.sym(Fl.Step, Fl.State.run(m, N(st, ps), Fl.Step.next{u}), a, e) : {Rf.is_next(_) == False{} : Bool}; i)), e)

def moved.where(+st: Bls(), +ps: Pts(), +c: Fl.Code, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), w: E.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(c, h, all))) -> H.Same.code(Fs.Prog{st, ps}, c, C(c, t)):
  match w:
    case Inl{Tuple{a, b}}:
      Inl{(all, ((%a : Tr(H.Code.is_framed(c, _, all)); o), (%Equal.sym(Gb.Hoists(), t, Sy.E(), b) : {c == C(c, _) : Fl.Code}; Equal.sym(Fl.Code, C(c, Sy.E()), c, Sy.code.empty(c)))))}
    case Inr{Tuple{a, b}}:
      Inr{(h, (all, (a, (o, Equal.cong(Gb.Hoists(), Fl.Code, z => C(c, z), H.Home.hoists(all), t, Equal.sym(Gb.Hoists(), t, H.Home.hoists(all), b))))))}

def moved(s: Fl.State, +st: Bls(), +ps: Pts(), +u: Fl.State, r: S.Same(st, ps, s, u)) -> H.Moved(Fs.Prog{st, ps}, s, u):
  match s:
    case Fl.State{+c, +e, +fs}:
      (+h, r1) = r
      (+all, r2) = r1
      (+t, r3) = r2
      (g, q) = r3
      (w, o) = g
      %q : H.Moved(Fs.Prog{st, ps}, Fl.State{c, e, fs}, _)
      (moved.where(st, ps, c, h, all, t, w, o), ({==}, {==}))

def follows(r: Fl.Step, +st: Bls(), +ps: Pts(), +n: Nat, +k: Vm(), +i: In(), h: Res(st, ps, 0n, n, Fs.Turn.start(k, i), Fs.Turn.start(k, i), r)) -> H.Follows(Fs.Prog{st, ps}, r, n, k, i):
  match r h:
    case Fl.Step.done{+v} Tuple{+m, Tuple{a, l}}:
      more.end(st, ps, m, n, Fs.Turn.start(k, i), Fl.Step.done{v}, {==}, a, (%K.add.zero(m) : Le(_, n); l))
    case Fl.Step.stuck{} Tuple{+m, Tuple{a, l}}:
      more.end(st, ps, m, Nat.double(n), Fs.Turn.start(k, i), Fl.Step.stuck{}, {==}, a, l)
    case Fl.Step.wrong{} Tuple{+m, Tuple{a, l}}:
      more.end(st, ps, m, Nat.double(n), Fs.Turn.start(k, i), Fl.Step.wrong{}, {==}, a, l)
    case Fl.Step.next{+q} Tuple{+z, Tuple{+s1, Tuple{+u1, Tuple{+m, Tuple{Tuple{a, b}, Tuple{c, d}}}}}}:
      (z, (s1, (u1, (a, ((%Equal.trans(Nat, m, Nat.add(m, 0n), Nat.add(S.W(st, ps, H.State.frames(s1)), Nat.add(H.Hoist.late(z), n)), Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)), c) : {Fl.State.run(_, N(st, ps), Fl.Step.next{Fs.Turn.start(k, i)}) == Fl.Step.next{u1} : Fl.Step}; b), moved(s1, st, ps, u1, d))))))

def start.more(k: Vm(), +st: Bls(), +ps: Pts(), +i: In()) -> {S.W(st, ps, H.State.frames(Fs.Turn.start(k, i))) == 0n : Nat}:
  match k:
    case None{}:
      {==}
    case Some{_}:
      {==}

# LAW: H.Turns.follow
def turns.follow(+p: Fs.Prog, +ok: Tr(Fs.Prog.is_ok(p)), +framed: Tr(H.Prog.is_framed(p)), +k: Vm(), +i: In(), +n: Nat) -> H.Follows(p, H.Goes(n, H.Old(p), k, i), n, k, i):
  match p:
    case Fs.Prog{+st, +ps}:
      follows(Fl.State.run(n, O(st, ps), Fl.Step.next{Fs.Turn.start(k, i)}), st, ps, n, k, i, run(n, st, ps, (ok, framed), 0n, Fs.Turn.start(k, i), Fs.Turn.start(k, i), Inl{(start.more(k, st, ps, i), start.same(k, st, ps, i))}))

def turns() -> H.Turns.follow():
  +p => ok => framed => +k => +i => +n => turns.follow(p, ok, framed, k, i, n)
