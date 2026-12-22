# Kinds: Mat
# ==========

import Base
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./ops.bend as O
import ./codes.bend as C
import ./outs.bend as Ou
import ./nodes.bend as N

# The fields of a constructor
# ---------------------------

# the n sorts from the level i are terms
def Run(n: Nat, -X: List<&2, K.Sort>, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({K.Sorts.at(X, i) == Some{K.Sort.term{}} : Maybe<&2, K.Sort>}, Run(p, X, 1n+i))

def run.con(n: Nat, -X: List<&2, K.Sort>, -a: K.Sort, +i: Nat, h: Run(n, X, i)) -> Run(n, Con{a, X}, 1n+i):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (h0, hr) = h
      (h0, run.con(p, X, a, 1n+i, hr))

def run.terms(n: Nat) -> Run(n, K.Sorts.terms(n), 0n):
  match n:
    case 0n:
      Unit{}
    case 1n+ +p:
      ({==}, run.con(p, K.Sorts.terms(p), K.Sort.term{}, 0n, run.terms(p)))

def len.terms(n: Nat) -> {O.len(K.Sorts.terms(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, m => 1n+m, O.len(K.Sorts.terms(p)), p, len.terms(p))

def from.terms(n: Nat, +i: Nat, +xs: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, h: Run(n, X, i), g: K.Terms(xs, kd, X)) -> K.Terms(Nv.Atoms.from(n, i, xs), kd, X):
  match n:
    case 0n:
      g
    case 1n+p:
      (h0, hr) = h
      from.terms(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, kd, X, hr, (h0, g))

# the sorts in the case of a constructor with n fields
def Xn(n: Nat) -> List<&2, K.Sort>:
  K.Sorts.append(N.X5(), K.Sorts.terms(n))

def xn.run(+n: Nat) -> Run(n, Xn(n), 5n):
  +X = K.Sorts.terms(n)
  +T = {K.Sort.term{} : K.Sort}
  +L = {K.Sort.list{} : K.Sort}
  run.con(n, Con{L, Con{L, Con{T, Con{L, X}}}}, L, 4n, run.con(n, Con{L, Con{T, Con{L, X}}}, L, 3n, run.con(n, Con{T, Con{L, X}}, L, 2n,
    run.con(n, Con{L, X}, T, 1n, run.con(n, X, L, 0n, run.terms(n))))))

def xn.len(+n: Nat) -> {O.len(Xn(n)) == Nat.add(5n, n) : Nat}:
  Equal.cong(Nat, Nat, m => 5n+m, O.len(K.Sorts.terms(n)), n, len.terms(n))

# Codes
# -----

def case.code(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sort>,
  t: O.Tr(kd, X0, X0, o, K.Sort.list{}), +he: K.As(Nv.Atom.e(), kd, X0, K.Sort.list{}), +hz: K.As(Nv.Atom.all(), kd, X0, K.Sort.list{}), k: K.Kd(c, kd, C.Env(ps, me), K.Sort.term{})) ->
  K.Kd(Nv.Mat.case.code(me, o, s, s2, ps, c), kd, X0, K.Sort.term{}):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      (+X, hx, +x, ha, hn) = t
      O.ex.kd(ops, kd, X0, X, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ps, p, c), K.Sort.term{}, hx,
        C.trim.kd(ps, me, s, s2, Nv.Atom.e(), n, p, c, kd, X, K.Sort.term{}, O.as.ext(Nv.Atom.e(), kd, X0, X, K.Sort.list{}, x, he), hn,
          C.pv.of(ps, me, kd, X, p, ha, O.as.ext(Nv.Atom.all(), kd, X0, X, K.Sort.list{}, x, hz)), k))

def mat.one(+me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: K.Kd(ch, kd, C.Env(Nv.Mat.hit(Nv.Mode.one{}, ps), me), K.Sort.term{}), km: K.Kd(cm, kd, C.Env(Nv.Mat.miss(Nv.Mode.one{}, ps), me), K.Sort.term{})) ->
  K.Kd(Nv.Mat.code(me, Nv.Mode.one{}, k, ps, sh, ch, sm, cm), kd, C.E3(), K.Sort.term{}):
  +hs = Nv.Mat.hit(Nv.Mode.one{}, ps)
  +ms = Nv.Mat.miss(Nv.Mode.one{}, ps)
  ({==}, {==}, Unit{}, {==}, {==},
    C.trim.kd(hs, me, sh, sm, Nv.Atom.e(), 7n, Cd.Atom.loc{6n}, ch, kd, N.X7(), K.Sort.term{}, {==}, {==}, C.pv.of(hs, me, kd, N.X7(), Cd.Atom.loc{6n}, {==}, {==}), kh),
    C.trim.kd(ms, me, sm, sh, Nv.Atom.e(), 7n, Nv.Atom.p(), cm, kd, N.X7(), K.Sort.term{}, {==}, {==}, C.pv.of(ms, me, kd, N.X7(), Nv.Atom.p(), {==}, {==}), km))

def mat.two(+me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: K.Kd(ch, kd, C.Env(Nv.Mat.hit(Nv.Mode.two{}, ps), me), K.Sort.term{}), km: K.Kd(cm, kd, C.Env(Nv.Mat.miss(Nv.Mode.two{}, ps), me), K.Sort.term{})) ->
  K.Kd(Nv.Mat.code(me, Nv.Mode.two{}, k, ps, sh, ch, sm, cm), kd, C.E3(), K.Sort.term{}):
  +hs = Nv.Mat.hit(Nv.Mode.two{}, ps)
  +ms = Nv.Mat.miss(Nv.Mode.two{}, ps)
  ({==}, {==}, {==}, {==}, {==}, {==}, {==},
    C.trim.kd(hs, me, sh, sm, Nv.Atom.e(), 9n, Cd.Atom.loc{8n}, ch, kd, N.X9(), K.Sort.term{}, {==}, {==}, C.pv.of(hs, me, kd, N.X9(), Cd.Atom.loc{8n}, {==}, {==}), kh),
    {==}, {==}, {==}, {==},
    C.trim.kd(ms, me, sm, sh, Nv.Atom.e(), 11n, Cd.Atom.loc{10n}, cm, kd, N.X11(), K.Sort.term{}, {==}, {==}, C.pv.of(ms, me, kd, N.X11(), Cd.Atom.loc{10n}, {==}, {==}), km))

def mat.case(+me: Maybe<&2, List<&2, Word(8n)>>, +n: Nat, -k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: K.Kd(ch, kd, C.Env(Nv.Mat.hit(Nv.Mode.case{n}, ps), me), K.Sort.term{}), km: K.Kd(cm, kd, C.Env(Nv.Mat.miss(Nv.Mode.case{n}, ps), me), K.Sort.term{})) ->
  K.Kd(Nv.Mat.code(me, Nv.Mode.case{n}, k, ps, sh, ch, sm, cm), kd, C.E3(), K.Sort.term{}):
  +hs = Nv.Mat.hit(Nv.Mode.case{n}, ps)
  +ms = Nv.Mat.miss(Nv.Mode.case{n}, ps)
  +xs = Nv.Atoms.from(n, 5n, Nil{})
  ({==}, {==},
    case.code(me, Nv.Ops.rebuild(xs, Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, hs, ch, kd, Xn(n),
      O.tr.rebuild(xs, kd, Xn(n), Xn(n), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}, {==}, xn.len(n), {==}, from.terms(n, 5n, Nil{}, kd, Xn(n), xn.run(n), Unit{})), {==}, {==}, kh),
    C.trim.kd(ms, me, sm, sh, Nv.Atom.e(), 5n, Nv.Atom.p(), cm, kd, N.X5(), K.Sort.term{}, {==}, {==}, C.pv.of(ms, me, kd, N.X5(), Nv.Atom.p(), {==}, {==}), km))

def mat.code(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Mode, -k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: K.Kd(ch, kd, C.Env(Nv.Mat.hit(o, ps), me), K.Sort.term{}), km: K.Kd(cm, kd, C.Env(Nv.Mat.miss(o, ps), me), K.Sort.term{})) ->
  K.Kd(Nv.Mat.code(me, o, k, ps, sh, ch, sm, cm), kd, C.E3(), K.Sort.term{}):
  match o:
    case Nv.Mode.one{}:
      mat.one(me, k, ps, sh, ch, sm, cm, kd, kh, km)
    case Nv.Mode.two{}:
      mat.two(me, k, ps, sh, ch, sm, cm, kd, kh, km)
    case Nv.Mode.case{+n}:
      mat.case(me, n, k, ps, sh, ch, sm, cm, kd, kh, km)
    case Nv.Mode.unit{}:
      +hs = Nv.Mat.hit(Nv.Mode.unit{}, ps)
      C.enter.kd(hs, me, Nv.Atom.e(), Nv.Atom.p(), ch, kd, C.E3(), K.Sort.term{}, {==}, C.pv.of(hs, me, kd, C.E3(), Nv.Atom.p(), {==}, {==}), kh)
    case Nv.Mode.none{}:
      Unit{}

def mat.k(+me: Maybe<&2, List<&2, Word(8n)>>, +ps: List<&2, Nv.Pend>, +o: Nv.Mode, -k: List<&2, Word(8n)>, h: Nv.Out, m: Nv.Out, +kd: List<&2, Cd.Def>,
  wh: Ou.OutK(h, kd, C.Env(Nv.Mat.hit(o, Nv.Pend.some(ps)), me)), wm: Ou.OutK(m, kd, C.Env(Nv.Mat.miss(o, Nv.Pend.some(ps)), me))) -> Ou.OutK(Nv.Mat.out(me, ps, o, k, h, m), kd, C.Env(ps, me)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (kh, _, _) = wh
      (km, _, _) = wm
      Ou.fun.k(ps, me, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ps), sh, ch, sm, cm), kd, mat.code(me, o, k, Nv.Pend.some(ps), sh, ch, sm, cm, kd, kh, km))
