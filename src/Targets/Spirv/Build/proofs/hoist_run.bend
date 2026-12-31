# frames in time: a run
# =====================
#
# States.follow and Turns.follow of hoist_both.bend, by induction on the steps of the run with both versions.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_both.bend as Hb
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

def Gos() -> Data:
  List<&2, Bool>

def Le(a: Nat, b: Nat) -> Data:
  Tr(Nat.is_le(a, b))

def Len(gos: Gos()) -> Nat:
  List.length(&2, Bool, gos)

def P(st: Bls(), ps: Pts()) -> Fs.Prog:
  Fs.Prog{st, ps}

def O(+st: Bls(), +ps: Pts()) -> Bls():
  S.O(st, ps)

def N(+st: Bls(), +ps: Pts(), +ch: Bool) -> Bls():
  S.N(st, ps, ch)

# j steps of p
def Old(+st: Bls(), +ps: Pts(), +j: Nat, +s: Fl.State) -> Fl.Step:
  Fl.State.run(j, H.Old(Fs.Prog{st, ps}), Fl.Step.next{s})

def Follow(+st: Bls(), +ps: Pts(), +w: Nat, +n: Nat, +s: Fl.State, r: Fl.Step) -> Data:
  Hb.Follows(Fs.Prog{st, ps}, w, n, s, r)

# The same place, in the words of the law
# ---------------------------------------

def code.to(+ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, g: S.Go(ps, h, all, t, c)) -> Hb.Same.code(ps, c, S.C(c, t)):
  match g:
    case Inl{e}:
      Inl{(%Equal.sym(Gb.Hoists(), t, Sy.E(), e) : {c == S.C(c, _) : Fl.Code}; Equal.sym(Fl.Code, S.C(c, Sy.E()), c, Sy.code.empty(c)))}
    case Inr{Tuple{Tuple{i, e}, o}}:
      Inr{(h, (all, (i, (o, Equal.cong(Gb.Hoists(), Fl.Code, z => S.C(c, z), H.Home.hoists(all), t, Equal.sym(Gb.Hoists(), t, H.Home.hoists(all), e))))))}

def same.to(s: Fl.State, +st: Bls(), +ps: Pts(), +w: Nat, +u: Fl.State, r: S.Same(st, ps, w, s, u)) -> Hb.Same(ps, w, s, u):
  match s:
    case Fl.State{+c, +e, +fs}:
      (+h, r1) = r
      (+all, r2) = r1
      (+t, r3) = r2
      (+gs, r4) = r3
      (r5, q) = r4
      (g, k) = r5
      %q : Hb.Same(ps, w, Fl.State{c, e, fs}, _)
      (code.to(ps, h, all, t, c, g), ({==}, k))

def same.code(+st: Bls(), +ps: Pts(), +w: Nat, +c: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Fl.Code, +gs: List<&2, Fl.Frame>, k: Hb.Stack(ps, w, fs, gs), g: Hb.Same.code(ps, c, d)) -> S.Same(st, ps, w, Fl.State{c, e, fs}, Fl.State{d, e, gs}):
  match g:
    case Inl{q}:
      (Nt.Home.rt{}, (Nil{}, (Sy.E(), (gs, ((Inl{{==}}, k), Equal.cong(Fl.Code, Fl.State, z => Fl.State{z, e, gs}, S.C(c, Sy.E()), d, Equal.trans(Fl.Code, S.C(c, Sy.E()), c, d, Sy.code.empty(c), q)))))))
    case Inr{Tuple{+h, Tuple{+all, Tuple{i, Tuple{o, q}}}}}:
      (h, (all, (H.Home.hoists(all), (gs, ((Inr{((i, {==}), o)}, k), Equal.cong(Fl.Code, Fl.State, z => Fl.State{z, e, gs}, S.C(c, H.Home.hoists(all)), d, q))))))

def same.of(s: Fl.State, u: Fl.State, +st: Bls(), +ps: Pts(), +w: Nat, r: Hb.Same(ps, w, s, u)) -> S.Same(st, ps, w, s, u):
  match s u:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +a, +gs}:
      (g, r1) = r
      (q, k) = r1
      %q : S.Same(st, ps, w, Fl.State{c, e, fs}, Fl.State{d, _, gs})
      same.code(st, ps, w, c, e, fs, d, gs, k, g)

# More steps of p at the start
# ----------------------------

def old.on(+st: Bls(), +ps: Pts(), +j: Nat, +m: Nat, +s: Fl.State, +s1: Fl.State, +a: Fl.Step, so: {Old(st, ps, j, s) == Fl.Step.next{s1} : Fl.Step}, h: {Old(st, ps, m, s1) == a : Fl.Step}) -> {Old(st, ps, Nat.add(j, m), s) == a : Fl.Step}:
  Equal.trans(Fl.Step, Old(st, ps, Nat.add(j, m), s), Fl.State.run(m, H.Old(Fs.Prog{st, ps}), Old(st, ps, j, s)), a, Rf.run.add(j, m, H.Old(Fs.Prog{st, ps}), Fl.Step.next{s}),
    (%Equal.sym(Fl.Step, Old(st, ps, j, s), Fl.Step.next{s1}, so) : {Fl.State.run(m, H.Old(Fs.Prog{st, ps}), _) == a : Fl.Step}; h))

def old.end(+st: Bls(), +ps: Pts(), +j: Nat, +x: Nat, +y: Nat, +s: Fl.State, +s1: Fl.State, +a: Fl.Step, +e: {Nat.add(j, x) == y : Nat}, so: {Old(st, ps, j, s) == Fl.Step.next{s1} : Fl.Step}, h: {Old(st, ps, x, s1) == a : Fl.Step}) -> {Old(st, ps, y, s) == a : Fl.Step}:
  %e : {Old(st, ps, _, s) == a : Fl.Step}
  old.on(st, ps, j, x, s, s1, a, so, h)

def ends(+st: Bls(), +ps: Pts(), +j: Nat, +x: Nat, +y: Nat, +s: Fl.State, +s1: Fl.State, +a: Fl.Step, +e: {Nat.add(j, x) == y : Nat}, so: {Old(st, ps, j, s) == Fl.Step.next{s1} : Fl.Step}, h: Either<&2, &2, {Old(st, ps, x, s1) == Fl.Step.wrong{} : Fl.Step}, {Old(st, ps, x, s1) == a : Fl.Step}>) ->
  Either<&2, &2, {Old(st, ps, y, s) == Fl.Step.wrong{} : Fl.Step}, {Old(st, ps, y, s) == a : Fl.Step}>:
  match h:
    case Inl{q}:
      Inl{old.end(st, ps, j, x, y, s, s1, Fl.Step.wrong{}, e, so, q)}
    case Inr{q}:
      Inr{old.end(st, ps, j, x, y, s, s1, a, e, so, q)}

def le.add.r(+a: Nat, +b: Nat, c: Nat, +h: Le(a, b)) -> Le(Nat.add(a, c), Nat.add(b, c)):
  match c:
    case 0n:
      %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Le(_, Nat.add(b, 0n))
      %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Le(a, _)
      h
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(a, 1n+p), 1n+Nat.add(a, p), K.add.succ(a, p)) : Le(_, Nat.add(b, 1n+p))
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), K.add.succ(b, p)) : Le(1n+Nat.add(a, p), _)
      le.add.r(a, b, p, h)

# p goes from s to s1 in j steps
def lift(r: Fl.Step, +st: Bls(), +ps: Pts(), +j: Nat, +w: Nat, +w1: Nat, +n: Nat, +n1: Nat, +s: Fl.State, +s1: Fl.State, +so: {Old(st, ps, j, s) == Fl.Step.next{s1} : Fl.Step}, +e: {Nat.add(j, Nat.add(n1, w1)) == Nat.add(n, w) : Nat}, +l: Le(w1, Nat.add(w, j)), h: Follow(st, ps, w1, n1, s1, r)) -> Follow(st, ps, w, n, s, r):
  match r h:
    case Fl.Step.next{+u} Inl{q}:
      Inl{old.end(st, ps, j, Nat.add(n1, w1), Nat.add(n, w), s, s1, Fl.Step.wrong{}, e, so, q)}
    case Fl.Step.next{+u} Inr{Tuple{+late, Tuple{+m, Tuple{+v, Tuple{+t, Tuple{+x, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, +k}}}}}}}}}}:
      +i = H.Hoist.late(late)
      Inr{(late, (Nat.add(j, m), (v, (t, (x, (old.on(st, ps, j, m, s, s1, Fl.Step.next{t}, so, a), (b, (c,
        (K.trans4(Nat, Nat.add(Nat.add(j, m), v), Nat.add(j, Nat.add(m, v)), Nat.add(j, Nat.add(i, Nat.add(n1, w1))), Nat.add(i, Nat.add(j, Nat.add(n1, w1))), Nat.add(i, Nat.add(n, w)),
          K.add.assoc(j, m, v), Equal.cong(Nat, Nat, z => Nat.add(j, z), Nat.add(m, v), Nat.add(i, Nat.add(n1, w1)), d), K.add.swap(i, j, Nat.add(n1, w1)), Equal.cong(Nat, Nat, z => Nat.add(i, z), Nat.add(j, Nat.add(n1, w1)), Nat.add(n, w), e)),
        K.le.trans(v, Nat.add(w1, m), Nat.add(w, Nat.add(j, m)), k, (%K.add.assoc(w, j, m) : Le(Nat.add(w1, m), _); le.add.r(w1, Nat.add(w, j), m, l))))))))))))}
    case Fl.Step.done{+v} q:
      ends(st, ps, j, Nat.add(n1, w1), Nat.add(n, w), s, s1, Fl.Step.done{v}, e, so, q)
    case Fl.Step.stuck{} q:
      ends(st, ps, j, Nat.add(n1, w1), Nat.add(n, w), s, s1, Fl.Step.stuck{}, e, so, q)
    case Fl.Step.wrong{} q:
      ends(st, ps, j, Nat.add(n1, w1), Nat.add(n, w), s, s1, Fl.Step.wrong{}, e, so, q)

# When p ends
# -----------

def old.stop(+st: Bls(), +ps: Pts(), +n: Nat, +s: Fl.State, +a: Fl.Step, +i: {Rf.is_next(a) == False{} : Bool}, so: {Fl.State.step(O(st, ps), s) == a : Fl.Step}) -> {Old(st, ps, 1n+n, s) == a : Fl.Step}:
  %Equal.sym(Fl.Step, Fl.State.step(O(st, ps), s), a, so) : {Fl.State.run(n, H.Old(Fs.Prog{st, ps}), _) == a : Fl.Step}
  Rf.run.end(n, H.Old(Fs.Prog{st, ps}), a, i)

def wrong(r: Fl.Step, +st: Bls(), +ps: Pts(), +w: Nat, +n: Nat, +s: Fl.State, so: {Fl.State.step(O(st, ps), s) == Fl.Step.wrong{} : Fl.Step}) -> Follow(st, ps, w, 1n+n, s, r):
  match r:
    case Fl.Step.next{+u}:
      Inl{old.stop(st, ps, Nat.add(n, w), s, Fl.Step.wrong{}, {==}, so)}
    case Fl.Step.done{+v}:
      Inl{old.stop(st, ps, Nat.add(n, w), s, Fl.Step.wrong{}, {==}, so)}
    case Fl.Step.stuck{}:
      Inl{old.stop(st, ps, Nat.add(n, w), s, Fl.Step.wrong{}, {==}, so)}
    case Fl.Step.wrong{}:
      Inl{old.stop(st, ps, Nat.add(n, w), s, Fl.Step.wrong{}, {==}, so)}

def run.done(gos: Gos(), +p: Fs.Prog, +v: Fl.Val) -> {Hb.Run(gos, p, Fl.Step.done{v}) == Fl.Step.done{v} : Fl.Step}:
  match gos:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def run.stuck(gos: Gos(), +p: Fs.Prog) -> {Hb.Run(gos, p, Fl.Step.stuck{}) == Fl.Step.stuck{} : Fl.Step}:
  match gos:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# One step of the other run
# -------------------------

# what the rest of the run gives, from the states that come next
def Next(+st: Bls(), +ps: Pts(), +gos: Gos()) -> Type:
  @+w: Nat -> @+s: Fl.State -> @+u: Fl.State -> @r: S.Same(st, ps, w, s, u) -> Follow(st, ps, w, Len(gos), s, Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.next{u}))

def Goal(+st: Bls(), +ps: Pts(), +gos: Gos(), +w: Nat, +s: Fl.State, b: Fl.Step) -> Data:
  Follow(st, ps, w, 1n+Len(gos), s, Hb.Run(gos, Fs.Prog{st, ps}, b))

def late.sum(+n: Nat, +v: Nat) -> {Nat.add(2n, Nat.add(n, v)) == Nat.add(1n+n, 1n+v) : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(n, v), Nat.add(n, 1n+v), Equal.sym(Nat, Nat.add(n, 1n+v), 1n+Nat.add(n, v), K.add.succ(n, v)))

def one(a: Fl.Step, b: Fl.Step, +st: Bls(), +ps: Pts(), +gos: Gos(), +w: Nat, +s: Fl.State, +so: {Fl.State.step(O(st, ps), s) == a : Fl.Step}, r: S.Rel(st, ps, w, a, b), ih: Next(st, ps, gos)) -> Goal(st, ps, gos, w, s, b):
  match a b r:
    case Fl.Step.wrong{} +c _:
      wrong(Hb.Run(gos, Fs.Prog{st, ps}, c), st, ps, w, Len(gos), s, so)
    case Fl.Step.next{+s1} Fl.Step.next{+u1} Inl{z}:
      lift(Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.next{u1}), st, ps, 1n, w, w, 1n+Len(gos), Len(gos), s, s1, so, {==}, K.le.add(w, 1n), ih(w, s1, u1, z))
    case Fl.Step.next{+s1} Fl.Step.next{+u1} Inr{Tuple{+s2, Tuple{+v, Tuple{+a1, Tuple{+e, z}}}}}:
      %Equal.sym(Nat, w, 1n+v, e) : Goal(st, ps, gos, _, s, Fl.Step.next{u1})
      lift(Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.next{u1}), st, ps, 2n, 1n+v, v, 1n+Len(gos), Len(gos), s, s2,
        (%Equal.sym(Fl.Step, Fl.State.step(O(st, ps), s), Fl.Step.next{s1}, so) : {Fl.State.run(1n, H.Old(Fs.Prog{st, ps}), _) == Fl.Step.next{s2} : Fl.Step}; a1), late.sum(Len(gos), v), K.le.succ(v, Nat.add(v, 2n), K.le.add(v, 2n)), ih(v, s2, u1, z))
    case Fl.Step.done{+v} Fl.Step.done{+y} Tuple{+e, _}:
      %e : Goal(st, ps, gos, w, s, Fl.Step.done{_})
      %Equal.sym(Fl.Step, Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.done{v}), Fl.Step.done{v}, run.done(gos, Fs.Prog{st, ps}, v)) : Follow(st, ps, w, 1n+Len(gos), s, _)
      Inr{old.stop(st, ps, Nat.add(Len(gos), w), s, Fl.Step.done{v}, {==}, so)}
    case Fl.Step.stuck{} Fl.Step.stuck{} _:
      %Equal.sym(Fl.Step, Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.stuck{}), Fl.Step.stuck{}, run.stuck(gos, Fs.Prog{st, ps})) : Follow(st, ps, w, 1n+Len(gos), s, _)
      Inr{old.stop(st, ps, Nat.add(Len(gos), w), s, Fl.Step.stuck{}, {==}, so)}
    case Fl.Step.next{+s1} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.done{y}), z)
    case Fl.Step.next{+s1} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.stuck{}), z)
    case Fl.Step.next{+s1} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.wrong{}), z)
    case Fl.Step.done{+v} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.next{u1}), z)
    case Fl.Step.done{+v} Fl.Step.stuck{} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.stuck{}), z)
    case Fl.Step.done{+v} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.wrong{}), z)
    case Fl.Step.stuck{} Fl.Step.next{+u1} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.next{u1}), z)
    case Fl.Step.stuck{} Fl.Step.done{+y} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.done{y}), z)
    case Fl.Step.stuck{} Fl.Step.wrong{} z:
      Empty.absurd(Goal(st, ps, gos, w, s, Fl.Step.wrong{}), z)

# Between two pushes
# ------------------

def step.any(ch: Bool, +st: Bls(), +ps: Pts(), +m: Fl.State, +u2: Fl.State, n0: {Fl.State.step(N(st, ps, False{}), m) == Fl.Step.next{u2} : Fl.Step}, n1: {Fl.State.step(N(st, ps, True{}), m) == Fl.Step.next{u2} : Fl.Step}) -> {Fl.State.step(N(st, ps, ch), m) == Fl.Step.next{u2} : Fl.Step}:
  match ch:
    case False{}:
      n0
    case True{}:
      n1

def Tail(gos: Gos()) -> Gos():
  match gos:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def mid(gos: Gos(), +st: Bls(), +ps: Pts(), +w: Nat, +s: Fl.State, +s2: Fl.State, +m: Fl.State, +u2: Fl.State, +so: {Fl.State.step(O(st, ps), s) == Fl.Step.next{s2} : Fl.Step}, +n0: {Fl.State.step(N(st, ps, False{}), m) == Fl.Step.next{u2} : Fl.Step}, +n1: {Fl.State.step(N(st, ps, True{}), m) == Fl.Step.next{u2} : Fl.Step},
  +z: S.Same(st, ps, 1n+w, s2, u2), ih: Next(st, ps, Tail(gos))) -> Goal(st, ps, gos, w, s, Fl.Step.next{m}):
  match gos:
    case Nil{}:
      Inr{(True{}, (1n, (1n+w, (s2, (u2, (so, (n0, (same.to(s2, st, ps, 1n+w, u2, z), ({==}, (%Equal.trans(Nat, Nat.add(w, 1n), 1n+Nat.add(w, 0n), 1n+w, K.add.succ(w, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(w, 0n), w, K.add.zero(w))) : Le(_, Nat.add(w, 1n)); K.le.refl(Nat.add(w, 1n))))))))))))}
    case Con{+go, +rest}:
      %Equal.sym(Fl.Step, Fl.State.step(N(st, ps, go), m), Fl.Step.next{u2}, step.any(go, st, ps, m, u2, n0, n1)) : Follow(st, ps, w, 2n+Len(rest), s, Hb.Run(rest, Fs.Prog{st, ps}, _))
      lift(Hb.Run(rest, Fs.Prog{st, ps}, Fl.Step.next{u2}), st, ps, 1n, w, 1n+w, 2n+Len(rest), Len(rest), s, s2, so, Equal.cong(Nat, Nat, y => 1n+y, Nat.add(Len(rest), 1n+w), 1n+Nat.add(Len(rest), w), K.add.succ(Len(rest), w)),
        (%Equal.trans(Nat, Nat.add(w, 1n), 1n+Nat.add(w, 0n), 1n+w, K.add.succ(w, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(w, 0n), w, K.add.zero(w))) : Le(_, Nat.add(w, 1n)); K.le.refl(Nat.add(w, 1n))), ih(1n+w, s2, u2, z))

def both(+st: Bls(), +ps: Pts(), +go: Bool, +gos: Gos(), +w: Nat, +s: Fl.State, +u: Fl.State, r: Pu.Adv(st, ps, go, w, s, u), ih: Next(st, ps, gos), ih2: Next(st, ps, Tail(gos))) -> Goal(st, ps, gos, w, s, Fl.State.step(N(st, ps, go), u)):
  match r:
    case Inl{z}:
      one(Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps, go), u), st, ps, gos, w, s, {==}, z, ih)
    case Inr{Inl{e}}:
      wrong(Hb.Run(gos, Fs.Prog{st, ps}, Fl.State.step(N(st, ps, go), u)), st, ps, w, Len(gos), s, e)
    case Inr{Inr{Tuple{+s2, Tuple{+m, Tuple{+u2, Tuple{Tuple{+so, +sn}, Tuple{Tuple{+n0, +n1}, +z}}}}}}}:
      %Equal.sym(Fl.Step, Fl.State.step(N(st, ps, go), u), Fl.Step.next{m}, sn) : Goal(st, ps, gos, w, s, _)
      mid(gos, st, ps, w, s, s2, m, u2, so, n0, n1, z, ih2)

def same.adv(s: Fl.State, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +w: Nat, +u: Fl.State, r: S.Same(st, ps, w, s, u)) -> Pu.Adv(st, ps, ch, w, s, u):
  match s:
    case Fl.State{+c, +e, +fs}:
      (+h, r1) = r
      (+all, r2) = r1
      (+t, r3) = r2
      (+gs, r4) = r3
      (r5, q) = r4
      (+g, +k) = r5
      %q : Pu.Adv(st, ps, ch, w, Fl.State{c, e, fs}, _)
      Pu.step(c, st, ps, h, all, t, good, ch, e, w, fs, gs, k, g)

# The run
# -------

def zero(+st: Bls(), +ps: Pts(), +w: Nat, +s: Fl.State, +u: Fl.State, r: S.Same(st, ps, w, s, u)) -> Follow(st, ps, w, 0n, s, Fl.Step.next{u}):
  Inr{(False{}, (0n, (w, (s, (u, ({==}, ({==}, (same.to(s, st, ps, w, u, r), ({==}, (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : Le(w, _); K.le.refl(w)))))))))))}

def tail.le(gos: Gos(), +k: Nat, l: Le(Len(gos), k)) -> Le(Len(Tail(gos)), k):
  match gos:
    case Nil{}:
      l
    case Con{_, +rest}:
      K.le.trans(Len(rest), 1n+Len(rest), k, K.le.succ(Len(rest), Len(rest), K.le.refl(Len(rest))), l)

# k: at least as many as there are steps
def run(k: Nat, gos: Gos(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +l: Le(Len(gos), k), +w: Nat, +s: Fl.State, +u: Fl.State, +r: S.Same(st, ps, w, s, u)) -> Follow(st, ps, w, Len(gos), s, Hb.Run(gos, Fs.Prog{st, ps}, Fl.Step.next{u})):
  match k gos:
    case _ Nil{}:
      zero(st, ps, w, s, u, r)
    case 0n Con{+go, +rest}:
      K.ff(Follow(st, ps, w, 1n+Len(rest), s, Hb.Run(Con{go, rest}, Fs.Prog{st, ps}, Fl.Step.next{u})), l)
    case 1n+(+p) Con{+go, +rest}:
      both(st, ps, go, rest, w, s, u, same.adv(s, st, ps, good, go, w, u, r), +w1 => +s1 => +u1 => r1 => run(p, rest, st, ps, good, l, w1, s1, u1, r1), +w1 => +s1 => +u1 => r1 => run(p, Tail(rest), st, ps, good, tail.le(rest, p, l), w1, s1, u1, r1))

# LAW: Hb.States.follow
def states.follow(+p: Fs.Prog, +ok: Tr(Fs.Prog.is_ok(p)), +framed: Tr(H.Prog.is_framed(p)), +small: Tr(Hb.Prog.is_small(p)), +w: Nat, +s: Fl.State, +u: Fl.State, r: Hb.Same(Hb.Prog.parts(p), w, s, u), +gos: Gos()) -> Hb.Follows(p, w, Len(gos), s, Hb.Run(gos, p, Fl.Step.next{u})):
  match p:
    case Fs.Prog{+st, +ps}:
      run(Len(gos), gos, st, ps, ((ok, framed), small), K.le.refl(Len(gos)), w, s, u, same.of(s, u, st, ps, w, r))

def states() -> Hb.States.follow():
  +p => ok => framed => small => +w => +s => +u => same => +gos => states.follow(p, ok, framed, small, w, s, u, same, gos)

# A turn
# ------

def start(k: Maybe<&2, Fl.Val>, +ps: Pts(), +i: List<&2, Word(8n)>) -> Hb.Same(ps, 0n, Fs.Turn.start(k, i), Fs.Turn.start(k, i)):
  match k:
    case None{}:
      (Inl{{==}}, ({==}, ({==}, {==})))
    case Some{+f}:
      (Inl{{==}}, ({==}, ({==}, {==})))

# LAW: Hb.Turns.follow
def turns() -> Hb.Turns.follow():
  +p => ok => framed => small => +k => +i => +gos => states.follow(p, ok, framed, small, 0n, Fs.Turn.start(k, i), Fs.Turn.start(k, i), start(k, Hb.Prog.parts(p), i), gos)
