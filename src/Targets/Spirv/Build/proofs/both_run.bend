# frames in time: a run of the other program
# ==========================================
#
# The laws of ./both_spec.bend, by induction on the steps of the other program.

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
import ./both_find.bend as F
import ./both_enter.bend as Eb
import ./both_step.bend as S
import ./both_act.bend as A
import ./both_spec.bend as B
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./both_push.bend as Pu
import ./both_swap.bend as Sw
import ../../../../Shared/proofs/lin.bend as Li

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

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Len(fs: Frs()) -> Nat:
  S.Len(fs)

def In() -> Data:
  List<&2, Word(8n)>

def Fr(s: Fl.State) -> Frs():
  H.State.frames(s)

def Wrong() -> Fl.Step:
  Fl.Step.wrong{}

# States
# ------

def Codes(+ps: Pts(), +c: Fl.Code, +d: Fl.Code) -> Data:
  Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Gb.Hoists(), +t => K.P2(S.Go(ps, h, all, t, c), {C(c, t) == d : Fl.Code})>>>

def codes.to(+st: Bls(), +ps: Pts(), +c: Fl.Code, +d: Fl.Code, h: Codes(ps, c, d)) -> B.Codes(Fs.Prog{st, ps}, c, d):
  match h:
    case Tuple{+g, Tuple{+all, Tuple{+t, Tuple{Tuple{Inl{Tuple{+a, +b}}, +o}, +q}}}}:
      (g, (all, (o, Inl{(a, Equal.trans(Fl.Code, c, C(c, Sy.E()), d, Equal.sym(Fl.Code, C(c, Sy.E()), c, Sy.code.empty(c)), (%b : {C(c, _) == d : Fl.Code}; q)))})))
    case Tuple{+g, Tuple{+all, Tuple{+t, Tuple{Tuple{Inr{Tuple{+i, Inl{+b}}}, +o}, +q}}}}:
      (g, (all, (o, Inr{(i, Inl{Equal.trans(Fl.Code, c, C(c, Sy.E()), d, Equal.sym(Fl.Code, C(c, Sy.E()), c, Sy.code.empty(c)), (%b : {C(c, _) == d : Fl.Code}; q))})})))
    case Tuple{+g, Tuple{+all, Tuple{+t, Tuple{Tuple{Inr{Tuple{+i, Inr{+b}}}, +o}, +q}}}}:
      (g, (all, (o, Inr{(i, Inr{(%b : {C(c, _) == d : Fl.Code}; q)})})))

def codes.of(+st: Bls(), +ps: Pts(), +c: Fl.Code, +d: Fl.Code, h: B.Codes(Fs.Prog{st, ps}, c, d)) -> Codes(ps, c, d):
  match h:
    case Tuple{+g, Tuple{+all, Tuple{+o, Inl{Tuple{+a, +e}}}}}:
      (g, (all, (Sy.E(), ((Inl{(a, {==})}, o), Equal.trans(Fl.Code, C(c, Sy.E()), c, d, Sy.code.empty(c), e)))))
    case Tuple{+g, Tuple{+all, Tuple{+o, Inr{Tuple{+i, Inl{+e}}}}}}:
      (g, (all, (Sy.E(), ((Inr{(i, Inl{{==}})}, o), Equal.trans(Fl.Code, C(c, Sy.E()), c, d, Sy.code.empty(c), e)))))
    case Tuple{+g, Tuple{+all, Tuple{+o, Inr{Tuple{+i, Inr{+e}}}}}}:
      (g, (all, (H.Home.hoists(all), ((Inr{(i, Inr{{==}})}, o), e))))

def codes.same(+st: Bls(), +ps: Pts(), +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +e2: Fl.Val, +fs: Frs(), +zs: Frs(), h: Codes(ps, c, d), +v: {e == e2 : Fl.Val}, +k: B.Stacks(Fs.Prog{st, ps}, fs, zs)) -> S.Same(st, ps, Fl.State{c, e, fs}, Fl.State{d, e2, zs}):
  match h:
    case Tuple{+g, Tuple{+all, Tuple{+t, Tuple{o, q}}}}:
      (g, (all, (t, (o, ((q, v), k)))))

def moved(s: Fl.State, t: Fl.State, +st: Bls(), +ps: Pts(), h: S.Same(st, ps, s, t)) -> B.Moved(Fs.Prog{st, ps}, s, t):
  match s t h:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs} Tuple{+g, Tuple{+all, Tuple{+t1, Tuple{o, Tuple{Tuple{q, v}, k}}}}}:
      (codes.to(st, ps, c, d, (g, (all, (t1, (o, q))))), (v, k))

def same.of(s: Fl.State, t: Fl.State, +st: Bls(), +ps: Pts(), h: B.Moved(Fs.Prog{st, ps}, s, t)) -> S.Same(st, ps, s, t):
  match s t h:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs} Tuple{q, Tuple{+v, +k}}:
      codes.same(st, ps, c, d, e, e2, fs, zs, codes.of(st, ps, c, d, q), v, k)

# LAW: B.Both.swap
def both.swap(+p: Fs.Prog, +ok: Tr(Fs.Prog.is_ok(p)), +framed: Tr(H.Prog.is_framed(p)), +few: Tr(B.Prog.is_few(p)), +s: Fl.State, +t: Fl.State, +u: Fl.State, a: B.Moved(p, s, t), o: B.Other(p, t, u)) -> B.Moved(p, s, u):
  match p:
    case Fs.Prog{+st, +ps}:
      moved(s, u, st, ps, Sw.swap(st, ps, ((ok, framed), few), s, t, u, same.of(s, t, st, ps, a), o))

def swap() -> B.Both.swap():
  +p => ok => framed => few => +s => +t => +u => a => o => both.swap(p, ok, framed, few, s, t, u, a, o)

# How many frames more there are
# ------------------------------

def More(+fs: Frs(), +zs: Frs()) -> Data:
  Sigma<&2, &2, Nat, +w => {Len(zs) == Nat.add(w, Len(fs)) : Nat}>

def more.one(+fs: Frs(), +zs: Frs(), h: More(fs, zs)) -> Sigma<&2, &2, Nat, +w => {1n+Len(zs) == Nat.add(w, 1n+Len(fs)) : Nat}>:
  (+w, +e) = h
  (w, Equal.trans(Nat, 1n+Len(zs), 1n+Nat.add(w, Len(fs)), Nat.add(w, 1n+Len(fs)), Equal.cong(Nat, Nat, z => 1n+z, Len(zs), Nat.add(w, Len(fs)), e), Equal.sym(Nat, Nat.add(w, 1n+Len(fs)), 1n+Nat.add(w, Len(fs)), K.add.succ(w, Len(fs)))))

def more.two(+fs: Frs(), +zs: Frs(), h: More(fs, zs)) -> Sigma<&2, &2, Nat, +w => {2n+Len(zs) == Nat.add(w, 1n+Len(fs)) : Nat}>:
  (+w, +e) = h
  (1n+w, Equal.cong(Nat, Nat, z => 1n+z, 1n+Len(zs), Nat.add(w, 1n+Len(fs)), Equal.trans(Nat, 1n+Len(zs), 1n+Nat.add(w, Len(fs)), Nat.add(w, 1n+Len(fs)), Equal.cong(Nat, Nat, z => 1n+z, Len(zs), Nat.add(w, Len(fs)), e), Equal.sym(Nat, Nat.add(w, 1n+Len(fs)), 1n+Nat.add(w, Len(fs)), K.add.succ(w, Len(fs))))))

def more(fs: Frs(), zs: Frs(), +p: Fs.Prog, h: B.Stacks(p, fs, zs)) -> More(fs, zs):
  match fs zs h:
    case Nil{} Nil{} _:
      (0n, {==})
    case Nil{} Con{+y, +gr} k:
      Empty.absurd(More(Nil{}, Con{y, gr}), k)
    case Con{+x, +fr} Nil{} k:
      Empty.absurd(More(Con{x, fr}, Nil{}), k)
    case Con{+x, +fr} Con{+y, Nil{}} Tuple{_, k}:
      more.one(fr, Nil{}, more(fr, Nil{}, p, k))
    case Con{+x, +fr} Con{+y, Con{+z, +gr}} Inl{Tuple{_, k}}:
      more.one(fr, Con{z, gr}, more(fr, Con{z, gr}, p, k))
    case Con{+x, +fr} Con{+y, Con{+z, +gr}} Inr{Tuple{_, k}}:
      more.two(fr, gr, more(fr, gr, p, k))

def same.more(s: Fl.State, u: Fl.State, +st: Bls(), +ps: Pts(), h: S.Same(st, ps, s, u)) -> More(Fr(s), Fr(u)):
  match s u h:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs} Tuple{+g, Tuple{+all, Tuple{+t1, Tuple{_, Tuple{_, k}}}}}:
      more(fs, zs, Fs.Prog{st, ps}, k)

# One step
# --------

def adv(s: Fl.State, u: Fl.State, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +wn: Nat, h: S.Same(st, ps, s, u), +n: {Len(Fr(u)) == Nat.add(wn, Len(Fr(s))) : Nat}) -> Pu.Adv(st, ps, wn, s, u):
  match s u h:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs} Tuple{+g, Tuple{+all, Tuple{+t, Tuple{Tuple{+w, +o}, Tuple{Tuple{+q, +v}, +k}}}}}:
      %q : Pu.Adv(st, ps, wn, Fl.State{c, e, fs}, Fl.State{_, e2, zs})
      %v : Pu.Adv(st, ps, wn, Fl.State{c, e, fs}, Fl.State{C(c, t), _, zs})
      Pu.step(c, st, ps, g, all, t, good, e, fs, zs, wn, (k, n), w, o)

# m steps from a, then one more
def snoc(+bs: Bls(), +m: Nat, +a: Fl.State, +s: Fl.State, +r: Fl.Step, +e: {Fl.State.run(m, bs, Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(bs, s) == r : Fl.Step}) -> {Fl.State.run(1n+m, bs, Fl.Step.next{a}) == r : Fl.Step}:
  %Equal.trans(Nat, Nat.add(m, 1n), 1n+Nat.add(m, 0n), 1n+m, K.add.succ(m, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(m, 0n), m, K.add.zero(m))) : {Fl.State.run(_, bs, Fl.Step.next{a}) == r : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(m, 1n), bs, Fl.Step.next{a}), Fl.State.run(1n, bs, Fl.State.run(m, bs, Fl.Step.next{a})), r, Rf.run.add(m, 1n, bs, Fl.Step.next{a}),
    (%Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.next{a}), Fl.Step.next{s}, e) : {Fl.State.run(1n, bs, _) == r : Fl.Step}; g))

# Where the other program is
# --------------------------

# after n steps it is at t, with w frames more than p, which is at s after m steps from a
def Even(+st: Bls(), +ps: Pts(), +m: Nat, +s: Fl.State, +n: Nat, +t: Fl.State) -> Data:
  Sigma<&2, &2, Nat, +w => K.P2(S.Same(st, ps, s, t), K.P2({Len(Fr(t)) == Nat.add(w, Len(Fr(s))) : Nat}, {n == Nat.add(w, m) : Nat}))>

# or it has pushed g and not yet f', and is there after its next step
def Ahead(+st: Bls(), +ps: Pts(), +m: Nat, +s: Fl.State, +n: Nat, +t: Fl.State) -> Data:
  Sigma<&2, &2, Fl.State, +u => K.P2(K.P2({Fl.State.step(N(st, ps), t) == Fl.Step.next{u} : Fl.Step}, Pu.Between(ps, H.State.code(t))), Even(st, ps, m, s, 1n+n, u))>

def Place(+st: Bls(), +ps: Pts(), +a: Fl.State, +n: Nat, +t: Fl.State) -> Data:
  Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.State, +s => K.P2({Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, Either<&2, &2, Even(st, ps, m, s, n, t), Ahead(st, ps, m, s, n, t)>)>>

# p is wrong after so many steps
def Is.wrong(+st: Bls(), +ps: Pts(), +a: Fl.State) -> Data:
  Sigma<&2, &2, Nat, +m => {Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.wrong{} : Fl.Step}>

def Either.wrong(+st: Bls(), +ps: Pts(), +a: Fl.State, X: Data) -> Data:
  Either<&2, &2, X, Is.wrong(st, ps, a)>

def up(+n: Nat, +w: Nat, +m: Nat, +e: {n == Nat.add(w, m) : Nat}) -> {1n+n == Nat.add(w, 1n+m) : Nat}:
  Equal.trans(Nat, 1n+n, 1n+Nat.add(w, m), Nat.add(w, 1n+m), Equal.cong(Nat, Nat, z => 1n+z, n, Nat.add(w, m), e), Equal.sym(Nat, Nat.add(w, 1n+m), 1n+Nat.add(w, m), K.add.succ(w, m)))

def late.of(+st: Bls(), +ps: Pts(), +a: Fl.State, +m: Nat, +s: Fl.State, +s1: Fl.State, +s2: Fl.State, +n: Nat, +t1: Fl.State, +w: Nat, +e: {Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, +g1: {Fl.State.step(O(st, ps), s) == Fl.Step.next{s1} : Fl.Step}, +g2: {Fl.State.step(O(st, ps), s1) == Fl.Step.next{s2} : Fl.Step},
  +l: {1n+Len(Fr(t1)) == Nat.add(w, Len(Fr(s2))) : Nat}, +c: {n == Nat.add(w, m) : Nat}, +h: S.Same(st, ps, s2, t1), k: More(Fr(s2), Fr(t1))) -> Place(st, ps, a, 1n+n, t1):
  (+v, +q) = k
  +L = Len(Fr(s2))
  +wv = Li.cancel(L, 1n+v, w, Equal.trans(Nat, 1n+Nat.add(v, L), 1n+Len(Fr(t1)), Nat.add(w, L), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(v, L), Len(Fr(t1)), Equal.sym(Nat, Len(Fr(t1)), Nat.add(v, L), q)), l))
  +c1 = {(%Equal.sym(Nat, 1n+v, w, wv) : {n == Nat.add(_, m) : Nat}; c) : {n == 1n+Nat.add(v, m) : Nat}}
  (2n+m, (s2, (snoc(O(st, ps), 1n+m, a, s1, Fl.Step.next{s2}, snoc(O(st, ps), m, a, s, Fl.Step.next{s1}, e, g1), g2), Inl{(v, (h, (q, Equal.trans(Nat, 1n+n, 2n+Nat.add(v, m), Nat.add(v, 2n+m), Equal.cong(Nat, Nat, z => 1n+z, n, 1n+Nat.add(v, m), c1),
    Equal.sym(Nat, Nat.add(v, 2n+m), 2n+Nat.add(v, m), Equal.trans(Nat, Nat.add(v, 2n+m), 1n+Nat.add(v, 1n+m), 2n+Nat.add(v, m), K.add.succ(v, 1n+m), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(v, 1n+m), 1n+Nat.add(v, m), K.add.succ(v, m))))))))})))

def rel.on(+st: Bls(), +ps: Pts(), +a: Fl.State, +m: Nat, +s: Fl.State, +s1: Fl.State, +n: Nat, +t1: Fl.State, +w: Nat, +e: {Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(O(st, ps), s) == Fl.Step.next{s1} : Fl.Step}, +c: {n == Nat.add(w, m) : Nat}, r: S.Rel(st, ps, w, Fl.Step.next{s1}, Fl.Step.next{t1})) -> Place(st, ps, a, 1n+n, t1):
  match r:
    case Inl{Tuple{+l, +h}}:
      (1n+m, (s1, (snoc(O(st, ps), m, a, s, Fl.Step.next{s1}, e, g), Inl{(w, (h, (l, up(n, w, m, c))))})))
    case Inr{Tuple{+s2, Tuple{+g2, Tuple{+l, +h}}}}:
      late.of(st, ps, a, m, s, s1, s2, n, t1, w, e, g, g2, l, c, h, same.more(s2, t1, st, ps, h))

def rel.next(x: Fl.Step, +st: Bls(), +ps: Pts(), +a: Fl.State, +m: Nat, +s: Fl.State, +n: Nat, +t1: Fl.State, +w: Nat, +e: {Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(O(st, ps), s) == x : Fl.Step}, +c: {n == Nat.add(w, m) : Nat}, r: S.Rel(st, ps, w, x, Fl.Step.next{t1})) -> Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)):
  match x r:
    case Fl.Step.next{+s1} z:
      Inl{rel.on(st, ps, a, m, s, s1, n, t1, w, e, g, c, z)}
    case Fl.Step.wrong{} _:
      Inr{(1n+m, snoc(O(st, ps), m, a, s, Fl.Step.wrong{}, e, g))}
    case Fl.Step.done{+v} z:
      Empty.absurd(Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)), z)
    case Fl.Step.stuck{} z:
      Empty.absurd(Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)), z)

def Next.of(d: Fl.State, s: Fl.Step) -> Fl.State:
  match s:
    case Fl.Step.next{x}:
      x
    case Fl.Step.done{_}:
      d
    case Fl.Step.stuck{}:
      d
    case Fl.Step.wrong{}:
      d

def next.inj(+x: Fl.State, +y: Fl.State, e: {Fl.Step.next{x} == Fl.Step.next{y} : Fl.Step}) -> {x == y : Fl.State}:
  Equal.cong(Fl.Step, Fl.State, z => Next.of(x, z), Fl.Step.next{x}, Fl.Step.next{y}, e)

def adv.next(+st: Bls(), +ps: Pts(), +a: Fl.State, +m: Nat, +s: Fl.State, +n: Nat, +t: Fl.State, +t1: Fl.State, +w: Nat, +e: {Fl.State.run(m, O(st, ps), Fl.Step.next{a}) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(N(st, ps), t) == Fl.Step.next{t1} : Fl.Step}, +c: {n == Nat.add(w, m) : Nat}, r: Pu.Adv(st, ps, w, s, t)) -> Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)):
  match r:
    case Inl{z}:
      rel.next(Fl.State.step(O(st, ps), s), st, ps, a, m, s, n, t1, w, e, {==}, c, (%g : S.Rel(st, ps, w, Fl.State.step(O(st, ps), s), _); z))
    case Inr{Tuple{+s1, Tuple{+x, Tuple{+u, Tuple{Tuple{+g1, Tuple{+g2, +g3}}, Tuple{+b, Tuple{+l, +h}}}}}}}:
      +i = next.inj(x, t1, Equal.trans(Fl.Step, Fl.Step.next{x}, Fl.State.step(N(st, ps), t), Fl.Step.next{t1}, Equal.sym(Fl.Step, Fl.State.step(N(st, ps), t), Fl.Step.next{x}, g2), g))
      %i : Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, _))
      Inl{(1n+m, (s1, (snoc(O(st, ps), m, a, s, Fl.Step.next{s1}, e, g1), Inr{(u, ((g3, b), (1n+w, (h, (l, Equal.cong(Nat, Nat, z => 1n+z, 1n+n, Nat.add(w, 1n+m), up(n, w, m, c)))))))})))}

def place.next(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +t1: Fl.State, +g: {Fl.State.step(N(st, ps), t) == Fl.Step.next{t1} : Fl.Step}, h: Place(st, ps, a, n, t)) -> Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)):
  match h:
    case Tuple{+m, Tuple{+s, Tuple{+e, Inl{Tuple{+w, Tuple{+k, Tuple{+l, +c}}}}}}}:
      adv.next(st, ps, a, m, s, n, t, t1, w, e, g, c, adv(s, t, st, ps, good, w, k, l))
    case Tuple{+m, Tuple{+s, Tuple{+e, Inr{Tuple{+u, Tuple{Tuple{+g1, _}, +k}}}}}}:
      %next.inj(u, t1, Equal.trans(Fl.Step, Fl.Step.next{u}, Fl.State.step(N(st, ps), t), Fl.Step.next{t1}, Equal.sym(Fl.Step, Fl.State.step(N(st, ps), t), Fl.Step.next{u}, g1), g)) : Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, _))
      Inl{(m, (s, (e, Inl{k})))}

# A choice
# --------

def other.frames(t: Fl.State, +u: Fl.State, +st: Bls(), +ps: Pts(), o: B.Other(Fs.Prog{st, ps}, t, u)) -> {Fr(u) == Fr(t) : Frs()}:
  match t o:
    case Fl.State{+c, +e, +fs} Tuple{+k, Tuple{+bl, Tuple{+f, Tuple{+b, Tuple{_, Tuple{_, Tuple{_, +eu}}}}}}}:
      Equal.cong(Fl.State, Frs(), z => Fr(z), u, Fl.State{B.Block.code(Gb.Block.hoist(b, H.Home.hoists(bl))), e, fs}, eu)

def other.mid(t: Fl.State, +u: Fl.State, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), m: Pu.Between(ps, H.State.code(t)), o: B.Other(Fs.Prog{st, ps}, t, u)) -> Empty:
  match t o:
    case Fl.State{+c, +e, +fs} Tuple{+k, Tuple{+bl, Tuple{+f, Tuple{+b, Tuple{Tuple{+j, +fd}, Tuple{+early, Tuple{+cb, _}}}}}}}:
      Sw.not.mid(st, ps, good, c, m, k, bl, j, f, b, fd, early, cb)

def place.other(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +u: Fl.State, h: Place(st, ps, a, n, t), +o: B.Other(Fs.Prog{st, ps}, t, u)) -> Place(st, ps, a, n, u):
  match h:
    case Tuple{+m, Tuple{+s, Tuple{+e, Inl{Tuple{+w, Tuple{+k, Tuple{+l, +c}}}}}}}:
      (m, (s, (e, Inl{(w, (Sw.swap(st, ps, good, s, t, u, k, o), ((%Equal.sym(Frs(), Fr(u), Fr(t), other.frames(t, u, st, ps, o)) : {Len(_) == Nat.add(w, Len(Fr(s))) : Nat}; l), c)))})))
    case Tuple{+m, Tuple{+s, Tuple{+e, Inr{Tuple{+x, Tuple{Tuple{_, +b}, _}}}}}}:
      Empty.absurd(Place(st, ps, a, n, u), other.mid(t, u, st, ps, good, b, o))

def place.pick(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +u: Fl.State, +h: Place(st, ps, a, n, t), o: Either<&2, &2, {t == u : Fl.State}, B.Other(Fs.Prog{st, ps}, t, u)>) -> Place(st, ps, a, n, u):
  match o:
    case Inl{e}:
      %e : Place(st, ps, a, n, _)
      h
    case Inr{x}:
      place.other(st, ps, good, a, n, t, u, h, x)

# All steps
# ---------

def or.next(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +t1: Fl.State, +g: {Fl.State.step(N(st, ps), t) == Fl.Step.next{t1} : Fl.Step}, h: Either.wrong(st, ps, a, Place(st, ps, a, n, t))) -> Either.wrong(st, ps, a, Place(st, ps, a, 1n+n, t1)):
  match h:
    case Inl{x}:
      place.next(st, ps, good, a, n, t, t1, g, x)
    case Inr{w}:
      Inr{w}

def or.pick(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +u: Fl.State, h: Either.wrong(st, ps, a, Place(st, ps, a, n, t)), o: Either<&2, &2, {t == u : Fl.State}, B.Other(Fs.Prog{st, ps}, t, u)>) -> Either.wrong(st, ps, a, Place(st, ps, a, n, u)):
  match h:
    case Inl{+x}:
      Inl{place.pick(st, ps, good, a, n, t, u, x, o)}
    case Inr{w}:
      Inr{w}

def walk(k: Nat, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.State, +n: Nat, +t: Fl.State, +u: Fl.State, h: Either.wrong(st, ps, a, Place(st, ps, a, n, t)), w: B.Walks(k, Fs.Prog{st, ps}, t, u)) -> Either.wrong(st, ps, a, Place(st, ps, a, Nat.add(k, n), u)):
  match k w:
    case 0n e:
      %e : Either.wrong(st, ps, a, Place(st, ps, a, n, _))
      h
    case 1n+(+j) Tuple{+t1, Tuple{+t2, Tuple{+g, Tuple{o, r}}}}:
      %K.add.succ(j, n) : Either.wrong(st, ps, a, Place(st, ps, a, _, u))
      walk(j, st, ps, good, a, 1n+n, t2, u, or.pick(st, ps, good, a, 1n+n, t1, t2, or.next(st, ps, good, a, n, t, t1, g, h), o), r)

# The end
# -------

def rel.ends(x: Fl.Step, y: Fl.Step, +st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), +m: Nat, +s: Fl.State, +w: Nat, +e: {H.Goes(m, O(st, ps), k, i) == Fl.Step.next{s} : Fl.Step}, +g: {Fl.State.step(O(st, ps), s) == x : Fl.Step}, r: S.Rel(st, ps, w, x, y)) -> Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, y, k, i)):
  match x y r:
    case Fl.Step.next{+xx} Fl.Step.next{+yy} z:
      Inl{Unit{}}
    case Fl.Step.done{+xx} Fl.Step.next{+yy} z:
      Inl{Unit{}}
    case Fl.Step.stuck{} Fl.Step.next{+yy} z:
      Inl{Unit{}}
    case Fl.Step.wrong{} Fl.Step.next{+yy} z:
      Inl{Unit{}}
    case Fl.Step.next{+xx} Fl.Step.done{+yy} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.done{yy}, k, i)), z)
    case Fl.Step.done{+xx} Fl.Step.done{+yy} z:
      Inl{(1n+m, (%z : {H.Goes(1n+m, O(st, ps), k, i) == Fl.Step.done{_} : Fl.Step}; snoc(O(st, ps), m, Fs.Turn.start(k, i), s, Fl.Step.done{xx}, e, g)))}
    case Fl.Step.stuck{} Fl.Step.done{+yy} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.done{yy}, k, i)), z)
    case Fl.Step.wrong{} Fl.Step.done{+yy} z:
      Inr{(1n+m, snoc(O(st, ps), m, Fs.Turn.start(k, i), s, Fl.Step.wrong{}, e, g))}
    case Fl.Step.next{+xx} Fl.Step.stuck{} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.stuck{}, k, i)), z)
    case Fl.Step.done{+xx} Fl.Step.stuck{} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.stuck{}, k, i)), z)
    case Fl.Step.stuck{} Fl.Step.stuck{} z:
      Inl{(1n+m, snoc(O(st, ps), m, Fs.Turn.start(k, i), s, Fl.Step.stuck{}, e, g))}
    case Fl.Step.wrong{} Fl.Step.stuck{} z:
      Inr{(1n+m, snoc(O(st, ps), m, Fs.Turn.start(k, i), s, Fl.Step.wrong{}, e, g))}
    case Fl.Step.next{+xx} Fl.Step.wrong{} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.wrong{}, k, i)), z)
    case Fl.Step.done{+xx} Fl.Step.wrong{} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.wrong{}, k, i)), z)
    case Fl.Step.stuck{} Fl.Step.wrong{} z:
      Empty.absurd(Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.Step.wrong{}, k, i)), z)
    case Fl.Step.wrong{} Fl.Step.wrong{} z:
      Inr{(1n+m, snoc(O(st, ps), m, Fs.Turn.start(k, i), s, Fl.Step.wrong{}, e, g))}

def ends.adv(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), +m: Nat, +s: Fl.State, +t: Fl.State, +w: Nat, +e: {H.Goes(m, O(st, ps), k, i) == Fl.Step.next{s} : Fl.Step}, r: Pu.Adv(st, ps, w, s, t)) -> Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.State.step(N(st, ps), t), k, i)):
  match r:
    case Inl{z}:
      rel.ends(Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps), t), st, ps, k, i, m, s, w, e, {==}, z)
    case Inr{Tuple{+s1, Tuple{+x, Tuple{+u, Tuple{Tuple{_, Tuple{+g2, _}}, _}}}}}:
      %Equal.sym(Fl.Step, Fl.State.step(N(st, ps), t), Fl.Step.next{x}, g2) : Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, _, k, i))
      Inl{Unit{}}


def ends(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +k: Vm(), +i: In(), +n: Nat, +t: Fl.State, h: Place(st, ps, Fs.Turn.start(k, i), n, t)) -> Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.State.step(N(st, ps), t), k, i)):
  match h:
    case Tuple{+m, Tuple{+s, Tuple{+e, Inl{Tuple{+w, Tuple{+j, Tuple{+l, +c}}}}}}}:
      ends.adv(st, ps, k, i, m, s, t, w, e, adv(s, t, st, ps, good, w, j, l))
    case Tuple{+m, Tuple{+s, Tuple{+e, Inr{Tuple{+u, Tuple{Tuple{+g, _}, _}}}}}}:
      %Equal.sym(Fl.Step, Fl.State.step(N(st, ps), t), Fl.Step.next{u}, g) : Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, _, k, i))
      Inl{Unit{}}

# the steps and the frames of both
def count(+w: Nat, +l: Nat, +m: Nat, +n: Nat, +z: Nat, +a: {z == Nat.add(w, l) : Nat}, +b: {n == Nat.add(w, m) : Nat}) -> {Nat.add(z, m) == Nat.add(l, n) : Nat}:
  %Equal.sym(Nat, z, Nat.add(w, l), a) : {Nat.add(_, m) == Nat.add(l, n) : Nat}
  %Equal.sym(Nat, n, Nat.add(w, m), b) : {Nat.add(Nat.add(w, l), m) == Nat.add(l, _) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(w, l), m), Nat.add(w, Nat.add(l, m)), Nat.add(l, Nat.add(w, m)), K.add.assoc(w, l, m), K.add.swap(l, w, m))

def Found(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), +n: Nat, +t: Fl.State) -> Data:
  Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Fl.State, +u => Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.State, +s => K.P2({Fl.State.run(H.Hoist.late(late), N(st, ps), Fl.Step.next{t}) == Fl.Step.next{u} : Fl.Step},
    K.P2({H.Goes(m, O(st, ps), k, i) == Fl.Step.next{s} : Fl.Step}, K.P2(B.Moved(Fs.Prog{st, ps}, s, u), {Nat.add(Len(Fr(u)), m) == Nat.add(Len(Fr(s)), Nat.add(H.Hoist.late(late), n)) : Nat})))>>>>

def found(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), +n: Nat, +t: Fl.State, h: Place(st, ps, Fs.Turn.start(k, i), n, t)) -> Found(st, ps, k, i, n, t):
  match h:
    case Tuple{+m, Tuple{+s, Tuple{+e, Inl{Tuple{+w, Tuple{+j, Tuple{+l, +c}}}}}}}:
      (False{}, (t, (m, (s, ({==}, (e, (moved(s, t, st, ps, j), count(w, Len(Fr(s)), m, n, Len(Fr(t)), l, c))))))))
    case Tuple{+m, Tuple{+s, Tuple{+e, Inr{Tuple{+u, Tuple{Tuple{+g, _}, Tuple{+w, Tuple{+j, Tuple{+l, +c}}}}}}}}}:
      (True{}, (u, (m, (s, (g, (e, (moved(s, u, st, ps, j), count(w, Len(Fr(s)), m, 1n+n, Len(Fr(u)), l, c))))))))

def start.same(k: Vm(), +st: Bls(), +ps: Pts(), +i: In()) -> S.Same(st, ps, Fs.Turn.start(k, i), Fs.Turn.start(k, i)):
  match k:
    case None{}:
      (Nt.Home.rt{}, (Nil{}, (Sy.E(), ((Inl{({==}, {==})}, {==}), ((Sy.code.empty(Fl.Code.jump{Nt.Fn.rt{Fs.Prog.start()}, [Fl.Atom.loc{0n}]}), {==}), Unit{})))))
    case Some{+f}:
      (Nt.Home.rt{}, (Nil{}, (Sy.E(), ((Inl{({==}, {==})}, {==}), (({==}, {==}), Unit{})))))

def start(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In()) -> Place(st, ps, Fs.Turn.start(k, i), 0n, Fs.Turn.start(k, i)):
  (0n, (Fs.Turn.start(k, i), ({==}, Inl{(0n, (start.same(k, st, ps, i), ({==}, {==})))})))

# LAW: B.Both.follow
def Follow(+p: Fs.Prog, +k: Vm(), +i: In(), +n: Nat, +t: Fl.State) -> Data:
  K.P2(B.Ends(p, Fl.State.step(H.New(p), t), k, i), Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Fl.State, +u => Sigma<&2, &2, Nat, +m => Sigma<&2, &2, Fl.State, +s => K.P2({Fl.State.run(H.Hoist.late(late), H.New(p), Fl.Step.next{t}) == Fl.Step.next{u} : Fl.Step},
    K.P2({H.Goes(m, H.Old(p), k, i) == Fl.Step.next{s} : Fl.Step}, K.P2(B.Moved(p, s, u), {Nat.add(Len(Fr(u)), m) == Nat.add(Len(Fr(s)), Nat.add(H.Hoist.late(late), n)) : Nat})))>>>>)

def wrong.no(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), -G: Data, right: B.Right(Fs.Prog{st, ps}, k, i), w: Is.wrong(st, ps, Fs.Turn.start(k, i))) -> G:
  (+m, e) = w
  Empty.absurd(G, right(m, e))

def follow.ends(+st: Bls(), +ps: Pts(), +k: Vm(), +i: In(), right: B.Right(Fs.Prog{st, ps}, k, i), +n: Nat, +t: Fl.State, f: Found(st, ps, k, i, n, t), e: Either.wrong(st, ps, Fs.Turn.start(k, i), B.Ends(Fs.Prog{st, ps}, Fl.State.step(N(st, ps), t), k, i))) -> Follow(Fs.Prog{st, ps}, k, i, n, t):
  match e:
    case Inl{x}:
      (x, f)
    case Inr{w}:
      wrong.no(st, ps, k, i, Follow(Fs.Prog{st, ps}, k, i, n, t), right, w)

def follow.place(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +k: Vm(), +i: In(), right: B.Right(Fs.Prog{st, ps}, k, i), +n: Nat, +t: Fl.State, h: Either.wrong(st, ps, Fs.Turn.start(k, i), Place(st, ps, Fs.Turn.start(k, i), n, t))) -> Follow(Fs.Prog{st, ps}, k, i, n, t):
  match h:
    case Inl{+x}:
      follow.ends(st, ps, k, i, right, n, t, found(st, ps, k, i, n, t, x), ends(st, ps, good, k, i, n, t, x))
    case Inr{w}:
      wrong.no(st, ps, k, i, Follow(Fs.Prog{st, ps}, k, i, n, t), right, w)

def both.follow(p: Fs.Prog, +ok: Tr(Fs.Prog.is_ok(p)), +framed: Tr(H.Prog.is_framed(p)), +few: Tr(B.Prog.is_few(p)), +k: Vm(), +i: In(), right: B.Right(p, k, i), +n: Nat, +t: Fl.State, walks: B.Walks(n, p, Fs.Turn.start(k, i), t)) -> Follow(p, k, i, n, t):
  match p:
    case Fs.Prog{+st, +ps}:
      +good = {((ok, framed), few) : Eb.Good(st, ps)}
      +a = Fs.Turn.start(k, i)
      follow.place(st, ps, good, k, i, right, n, t, (%K.add.zero(n) : Either.wrong(st, ps, a, Place(st, ps, a, _, t)); walk(n, st, ps, good, a, 0n, a, t, Inl{start(st, ps, k, i)}, walks)))

def follow() -> B.Both.follow():
  +p => ok => framed => few => +k => +i => right => +n => +t => walks => both.follow(p, ok, framed, few, k, i, right, n, t, walks)
