# flat: the shapes in Mat
# =======================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_ops.bend as O
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N

def Fits(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>) -> Data:
  Ou.Fits(c, kd, X)

# the two codes of a match give a term, and so does the match
def kd.of(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, h: Ou.Fits(c, kd, X)) -> K.Kd(c, kd, X, False{}):
  (_, k) = h
  k

# One of the two codes
# --------------------

# h, whose variables are a, or m, whose variables are b
def hit.k(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +n: Nat, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>,
  he: O.As(Nv.Atom.e(), kd, X, M.Wk(Nv.Mask.or(a, b))), hn: {K.Shs.length(X) == n : Nat}, hp: C.Pv(ps, me, kd, X, p), k: Ou.Fits(c, kd, C.Env(a, ps, me))) -> K.Kd(Nv.Code.trim(me, a, b, Nv.Atom.e(), n, ps, p, c), kd, X, False{}):
  C.trim.kd(ps, me, a, b, Nv.Atom.e(), n, p, c, kd, X, False{}, he, hn, hp, kd.of(c, kd, C.Env(a, ps, me), k))

def miss.k(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +n: Nat, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>,
  he: O.As(Nv.Atom.e(), kd, X, M.Wk(Nv.Mask.or(a, b))), hn: {K.Shs.length(X) == n : Nat}, hp: C.Pv(ps, me, kd, X, p), k: Ou.Fits(c, kd, C.Env(b, ps, me))) -> K.Kd(Nv.Code.trim(me, b, a, Nv.Atom.e(), n, ps, p, c), kd, X, False{}):
  C.trim.kd(ps, me, b, a, Nv.Atom.e(), n, p, c, kd, X, False{}, C.as.comm(Nv.Atom.e(), kd, X, a, b, he), hn, hp, kd.of(c, kd, C.Env(b, ps, me), k))

# A label that stands alone, or in a pair
# ---------------------------------------

def mat.one(+me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: Ou.Fits(ch, kd, C.Env(sh, rest, me)), km: Ou.Fits(cm, kd, C.Env(sm, Con{Nv.Pend.arg{t}, rest}, me))) ->
  Ou.Fits(Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), kd, C.E3(Nv.Mask.or(sh, sm), Con{Nv.Pend.arg{t}, rest}, me)):
  +ps = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
  +n = C.cnt(Con{Nv.Pend.arg{t}, rest})
  +X = N.X7(M.Wk(Nv.Mask.or(sh, sm)), n, C.all(me))
  +za = {N.see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==}) : O.Sees(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)})}
  ({==}, (Unit{}, (
    hit.k(rest, me, sh, sm, 7n, Cd.Atom.loc{6n}, ch, kd, X, {==}, {==}, C.pv.of(rest, me, kd, X, Cd.Atom.loc{6n}, (K.Sh.list{Ps.Nat.less(Ps.Nat.less(n))}, ({==}, N.left.arg(rest, t))), za), kh),
    miss.k(ps, me, sh, sm, 7n, Nv.Atom.p(), cm, kd, X, {==}, {==}, (N.see(Nv.Atom.p(), kd, X, K.Sh.list{n}, {==}), za), km))))

def mat.two(+me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: Ou.Fits(ch, kd, C.Env(sh, Con{Nv.Pend.arg{t}, rest}, me)), km: Ou.Fits(cm, kd, C.Env(sm, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}, me))) ->
  Ou.Fits(Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), kd, C.E3(Nv.Mask.or(sh, sm), Con{Nv.Pend.two{t}, rest}, me)):
  +hs = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
  +ms = {Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}} : List<&2, Nv.Pend>}
  +n = C.cnt(Con{Nv.Pend.two{t}, rest})
  +S = N.S2(K.Sh.term{}, K.Sh.list{Ps.Nat.less(n)})
  +X = N.X9(M.Wk(Nv.Mask.or(sh, sm)), n, C.all(me))
  +Y = K.Shs.append(X, [K.Sh.con{K.Sh.term{}, S}, N.S2(K.Sh.term{}, S)])
  +z = Ou.two.size(rest, t)
  ({==}, ({==}, ({==}, ({==}, ({==}, (
    hit.k(hs, me, sh, sm, 9n, Cd.Atom.loc{8n}, ch, kd, X, {==}, {==}, ((S, ({==}, z)), N.see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), kh),
    ({==}, ({==}, ({==}, ({==},
      miss.k(ms, me, sh, sm, 11n, Cd.Atom.loc{10n}, cm, kd, Y, {==}, {==}, ((N.S2(K.Sh.term{}, S), ({==}, ({==}, ({==}, z)))), N.see(Nv.Atom.all(), kd, Y, K.Sh.list{C.all(me)}, {==})), km)))))))))))

# A constructor with its fields
# -----------------------------

# the n values from the level i are values of terms
def Run(n: Nat, -X: List<&2, K.Sh>, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2({K.Shs.at(X, i) == Some{K.Sh.term{}} : Maybe<&2, K.Sh>}, Run(p, X, 1n+i))

def run.con(n: Nat, -X: List<&2, K.Sh>, -a: K.Sh, +i: Nat, h: Run(n, X, i)) -> Run(n, Con{a, X}, 1n+i):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (h0, hr) = h
      (h0, run.con(p, X, a, 1n+i, hr))

def run.terms(n: Nat) -> Run(n, K.Shs.terms(n), 0n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      ({==}, run.con(p, K.Shs.terms(p), K.Sh.term{}, 0n, run.terms(p)))

def len.terms(n: Nat) -> {K.Shs.length(K.Shs.terms(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, K.Shs.length(K.Shs.terms(p)), p, len.terms(p))

def from.terms(n: Nat, +i: Nat, +xs: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, h: Run(n, X, i), g: K.True(K.Atoms.are_terms(xs, kd, X))) -> K.True(K.Atoms.are_terms(Nv.Atoms.from(n, i, xs), kd, X)):
  match n:
    case 0n:
      g
    case 1n+p:
      (h0, hr) = h
      from.terms(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, kd, X, hr,
        B.and.i(K.Sh.is_term(K.Atom.sh(Cd.Atom.loc{i}, kd, X)), K.Atoms.are_terms(xs, kd, X), O.term.of(Cd.Atom.loc{i}, kd, X, K.Sh.term{}, h0, {==}), g))

# n values in front of m ones
def acc.from(n: Nat, +i: Nat, +xs: List<&2, Cd.Atom>, +m: Nat) -> {O.acc(Nv.Atoms.from(n, i, xs), m) == O.acc(xs, Nat.add(n, m)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      acc.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs}, m)

# the shapes in the case of a constructor with n fields
def Xn(u: K.Sh, c: Nat, z: Nat, n: Nat) -> List<&2, K.Sh>:
  K.Shs.append(N.X5(u, c, z), K.Shs.terms(n))

def xn.run(+u: K.Sh, +c: Nat, +z: Nat, +n: Nat) -> Run(n, Xn(u, c, z, n), 5n):
  +X = K.Shs.terms(n)
  +T = {K.Sh.term{} : K.Sh}
  +A = {K.Sh.list{c} : K.Sh}
  +Z = {K.Sh.list{z} : K.Sh}
  +D = {K.Sh.list{Ps.Nat.less(c)} : K.Sh}
  run.con(n, Con{A, Con{Z, Con{T, Con{D, X}}}}, u, 4n, run.con(n, Con{Z, Con{T, Con{D, X}}}, A, 3n, run.con(n, Con{T, Con{D, X}}, Z, 2n,
    run.con(n, Con{D, X}, T, 1n, run.con(n, X, D, 0n, run.terms(n))))))

def xn.len(-u: K.Sh, -c: Nat, -z: Nat, +n: Nat) -> {K.Shs.length(Xn(u, c, z, n)) == Nat.add(5n, n) : Nat}:
  Equal.cong(Nat, Nat, m => 5n+m, K.Shs.length(K.Shs.terms(n)), n, len.terms(n))

def case.code(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +sh: List<&2, Bool>, +sm: List<&2, Bool>, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>,
  t: O.Tr(kd, X0, X0, o, K.Sh.list{C.cnt(ps)}), +he: O.As(Nv.Atom.e(), kd, X0, M.Wk(Nv.Mask.or(sh, sm))), +hz: O.As(Nv.Atom.all(), kd, X0, K.Sh.list{C.all(me)}), k: Ou.Fits(c, kd, C.Env(sh, ps, me))) ->
  K.Kd(Nv.Mat.case.code(me, o, sh, sm, ps, c), kd, X0, False{}):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      (+X, (hx, (+x, (ha, hn)))) = t
      O.ex.kd(ops, kd, X0, X, Nv.Code.trim(me, sh, sm, Nv.Atom.e(), n, ps, p, c), False{}, hx,
        hit.k(ps, me, sh, sm, n, p, c, kd, X, O.as.ext(Nv.Atom.e(), kd, X0, X, M.Wk(Nv.Mask.or(sh, sm)), x, he), hn,
          C.pv.of(ps, me, kd, X, p, ha, N.see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, O.as.ext(Nv.Atom.all(), kd, X0, X, K.Sh.list{C.all(me)}, x, hz))), k))

def mat.case(+me: Maybe<&2, List<&2, Word(8n)>>, +n: Nat, -k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +kd: List<&2, Cd.Def>,
  few: K.True(Nat.is_lt(n, 16n)), kh: Ou.Fits(ch, kd, C.Env(sh, Con{Nv.Pend.fields{n, t}, rest}, me)), km: Ou.Fits(cm, kd, C.Env(sm, Con{Nv.Pend.two{t}, rest}, me))) ->
  Ou.Fits(Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), kd, C.E3(Nv.Mask.or(sh, sm), Con{Nv.Pend.two{t}, rest}, me)):
  +hs = {Con{Nv.Pend.fields{n, t}, rest} : List<&2, Nv.Pend>}
  +ms = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
  +c = C.cnt(Con{Nv.Pend.two{t}, rest})
  +u = M.Wk(Nv.Mask.or(sh, sm))
  +X = N.X5(u, c, C.all(me))
  +Y = Xn(u, c, C.all(me), n)
  +xs = Nv.Atoms.from(n, 5n, Nil{})
  +o = Nv.Ops.rebuild(xs, Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{})
  ({==}, (few, (
    case.code(me, o, sh, sm, hs, ch, kd, Y,
      (%acc.from(n, 5n, Nil{}, C.cnt(rest)) : O.Tr(kd, Y, Y, o, K.Sh.list{_});
        O.tr.rebuild(xs, kd, Y, Y, Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}, K.Sh.list{Ps.Nat.less(c)}, C.cnt(rest), {==}, xn.len(u, c, C.all(me), n), {==}, N.left.two(rest, t), from.terms(n, 5n, Nil{}, kd, Y, xn.run(u, c, C.all(me), n), {==}))),
      {==}, {==}, kh),
    miss.k(ms, me, sh, sm, 5n, Nv.Atom.p(), cm, kd, X, {==}, {==}, (N.see(Nv.Atom.p(), kd, X, K.Sh.list{c}, {==}), N.see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), km))))

# the label () after the fields, which the code knows
def mat.unit(+me: Maybe<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +t: Bool, +rest: List<&2, Nv.Pend>, +sh: List<&2, Bool>, +ch: Cd.Code, -sm: List<&2, Bool>, -cm: Cd.Code, +kd: List<&2, Cd.Def>,
  kh: Ou.Fits(ch, kd, C.Env(sh, rest, me))) -> Ou.Fits(Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.fields{0n, t}, rest}, sh, ch, sm, cm), kd, C.E3(sh, Con{Nv.Pend.fields{0n, t}, rest}, me)):
  (gc, kc) = kh
  +X = C.E3(sh, Con{Nv.Pend.fields{0n, t}, rest}, me)
  (Equal.trans(Bool, Ps.Code.gives(Nv.Code.enter(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch)), Ps.Code.gives(ch), False{}, C.gives.enter(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch), gc),
    C.enter.kd(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch, kd, X, sh, False{}, N.see(Nv.Atom.e(), kd, X, M.Wk(sh), {==}),
      C.pv.of(rest, me, kd, X, Nv.Atom.p(), N.see(Nv.Atom.p(), kd, X, K.Sh.list{C.cnt(rest)}, {==}), N.see(Nv.Atom.all(), kd, X, K.Sh.list{C.all(me)}, {==})), kc))
