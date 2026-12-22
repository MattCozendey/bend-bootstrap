# flat: the shapes in the environments of the naive codes
# ======================================================
#
# The code of a term starts with its environment list. When arguments wait, or in the case
# tree of a def, it has the pending list too, and the list of all arguments.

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

# Codes that end with a list
# --------------------------

def NoRet(c: Cd.Code) -> Data:
  match c:
    case Cd.Code.ret{_}:
      Empty
    case _:
      Unit

def gives.con(-a: Cd.Atom, -b: Cd.Atom, c: Cd.Code, n: NoRet(c)) -> {Ps.Code.gives(Cd.Code.con{a, b, c}) == Ps.Code.gives(c) : Bool}:
  match c:
    case Cd.Code.ret{+x}:
      Empty.absurd({Ps.Code.gives(Cd.Code.con{a, b, Cd.Code.ret{x}}) == Ps.Code.gives(Cd.Code.ret{x}) : Bool}, n)
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

# instructions that build lists do not change what a code ends with
def gives.ops(ops: List<&2, Nv.Op>, +c: Cd.Code, n: NoRet(c)) -> {Ps.Code.gives(Nv.Ops.code(ops, c)) == Ps.Code.gives(c) : Bool}:
  match ops:
    case Nil{}:
      {==}
    case Con{Nv.Op.open{+a}, +rest}:
      gives.ops(rest, Cd.Code.open{a, c}, Unit{})
    case Con{Nv.Op.con{+a, +b}, +rest}:
      Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(rest, Cd.Code.con{a, b, c})), Ps.Code.gives(Cd.Code.con{a, b, c}), Ps.Code.gives(c), gives.ops(rest, Cd.Code.con{a, b, c}, Unit{}), gives.con(a, b, c, n))
    case Con{Nv.Op.unpair{+a}, +rest}:
      gives.ops(rest, Cd.Code.unpair{a, c}, Unit{})

def enter.noret(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code) -> NoRet(Nv.Code.enter(ps, me, a, p, c)):
  match ps me:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      Unit{}
    case Con{_, _} _:
      Unit{}

def gives.enter(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code) -> {Ps.Code.gives(Nv.Code.enter(ps, me, a, p, c)) == Ps.Code.gives(c) : Bool}:
  match ps me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def gives.ops.enter(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> {Ps.Code.gives(Nv.Ops.enter(me, o, ps, p, c)) == Ps.Code.gives(c) : Bool}:
  match o:
    case Nv.Ops{+ops, +a, _}:
      Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(ops, Nv.Code.enter(ps, me, a, p, c))), Ps.Code.gives(Nv.Code.enter(ps, me, a, p, c)), Ps.Code.gives(c),
        gives.ops(ops, Nv.Code.enter(ps, me, a, p, c), enter.noret(ps, me, a, p, c)), gives.enter(ps, me, a, p, c))

def gives.trim(+me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) ->
  {Ps.Code.gives(Nv.Code.trim(me, a, b, e, n, ps, p, c)) == Ps.Code.gives(c) : Bool}:
  gives.ops.enter(me, Nv.Ops.trim(a, b, e, n, Nil{}), ps, p, c)

def gives.wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code) -> {Ps.Code.gives(Nv.Code.wait.of(o, a, b, f, c)) == Ps.Code.gives(f) : Bool}:
  match o:
    case Nv.Ops{+ops, +x, +n}:
      gives.ops(ops, Cd.Code.push{f, [x], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, Unit{})

def gives.wait(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code) -> {Ps.Code.gives(Nv.Code.wait(a, b, f, c)) == Ps.Code.gives(f) : Bool}:
  gives.wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c)

# Environments
# ------------

# how many values the pending list has at least, as the code knows it: a test only says
# that it has one, and the code knows of the next ones by the arguments after it
def cnt(ps: List<&2, Nv.Pend>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nv.Pend.arg{_}, Nil{}}:
      1n
    case Con{Nv.Pend.arg{_}, Con{p, rest}}:
      2n+cnt(Con{p, rest})
    case Con{Nv.Pend.two{_}, Nil{}}:
      0n
    case Con{Nv.Pend.two{_}, Con{p, rest}}:
      1n+cnt(Con{p, rest})
    case Con{Nv.Pend.field{_}, rest}:
      1n+cnt(rest)
    case Con{Nv.Pend.fields{n, _}, rest}:
      Nat.add(n, cnt(rest))

# the same for the list of all arguments, in the case tree of a function
def all(me: Maybe<&2, List<&2, Word(8n)>>) -> Nat:
  match me:
    case Some{_}:
      1n
    case None{}:
      0n

def E1(s: List<&2, Bool>) -> List<&2, K.Sh>:
  [M.Wk(s)]

def E3(s: List<&2, Bool>, ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, K.Sh>:
  [M.Wk(s), K.Sh.list{cnt(ps)}, K.Sh.list{all(me)}]

def Env(+s: List<&2, Bool>, ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, K.Sh>:
  match ps me:
    case Nil{} None{}:
      E1(s)
    case Nil{} Some{k}:
      E3(s, Nil{}, Some{k})
    case Con{p, rest} m:
      E3(s, Con{p, rest}, m)

# p is the pending list, and the value 2 is the list of all arguments, when a code has them
def Pv(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -p: Cd.Atom) -> Data:
  match ps me:
    case Nil{} None{}:
      Unit
    case Nil{} Some{k}:
      K.P2(O.Sees(p, kd, X, K.Sh.list{0n}), O.Sees(Nv.Atom.all(), kd, X, K.Sh.list{1n}))
    case Con{d, rest} m:
      K.P2(O.Sees(p, kd, X, K.Sh.list{cnt(Con{d, rest})}), O.Sees(Nv.Atom.all(), kd, X, K.Sh.list{all(m)}))

def pv.of(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -p: Cd.Atom,
  h: O.Sees(p, kd, X, K.Sh.list{cnt(ps)}), g: O.Sees(Nv.Atom.all(), kd, X, K.Sh.list{all(me)})) -> Pv(ps, me, kd, X, p):
  match ps me:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      (h, g)
    case Con{_, _} _:
      (h, g)

def pv.ext(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, -Y: List<&2, K.Sh>, +p: Cd.Atom, +x: O.Ext(X, Y), h: Pv(ps, me, kd, X, p)) ->
  Pv(ps, me, kd, Y, p):
  match ps me:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      (hp, ha) = h
      (O.sees.ext(p, kd, X, Y, K.Sh.list{0n}, x, hp), O.sees.ext(Nv.Atom.all(), kd, X, Y, K.Sh.list{1n}, x, ha))
    case Con{+d, +rest} +m:
      (hp, ha) = h
      (O.sees.ext(p, kd, X, Y, K.Sh.list{cnt(Con{d, rest})}, x, hp), O.sees.ext(Nv.Atom.all(), kd, X, Y, K.Sh.list{all(m)}, x, ha))

# a list of atoms whose shapes are known
def one.at(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -s: K.Sh, -F: List<&2, K.Sh> -> Data, h: O.As(a, kd, X, s), g: F([s])) -> K.With(K.Atoms.shs([a], kd, X), F):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{s}, h) : K.With(K.Shs.con(_, Some{Nil{}}), F)
  g

def three.at(-a: Cd.Atom, -b: Cd.Atom, -c: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -r: K.Sh, -s: K.Sh, -t: K.Sh, -F: List<&2, K.Sh> -> Data,
  ha: O.As(a, kd, X, r), hb: O.As(b, kd, X, s), hc: O.As(c, kd, X, t), g: F([r, s, t])) -> K.With(K.Atoms.shs([a, b, c], kd, X), F):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{r}, ha) : K.With(K.Shs.con(_, K.Shs.con(K.Atom.sh(b, kd, X), K.Shs.con(K.Atom.sh(c, kd, X), Some{Nil{}}))), F)
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(b, kd, X), Some{s}, hb) : K.With(K.Shs.con(Some{r}, K.Shs.con(_, K.Shs.con(K.Atom.sh(c, kd, X), Some{Nil{}}))), F)
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(c, kd, X), Some{t}, hc) : K.With(K.Shs.con(Some{r}, K.Shs.con(Some{s}, K.Shs.con(_, Some{Nil{}}))), F)
  g

# one captured value
def one.held(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, -s: K.Sh, -h: K.Sh, -F: List<&2, K.Sh> -> Data, e: O.As(a, kd, X, s), i: {K.Sh.held(Some{s}) == Some{h} : Maybe<&2, K.Sh>}, g: F([h])) ->
  K.With(K.Atoms.held([a], kd, X), F):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{s}, e) : K.With(K.Shs.con(K.Sh.held(_), Some{Nil{}}), F)
  %Equal.sym(Maybe<&2, K.Sh>, K.Sh.held(Some{s}), Some{h}, i) : K.With(K.Shs.con(_, Some{Nil{}}), F)
  g

# c with the lists a and p
def cut.one(+a: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +w: K.Sh, +g: Bool, h: O.Sees(a, kd, X, w), k: K.Kd(c, kd, [w], g)) -> K.Kd(Cd.Code.cut{[a], c}, kd, X, g):
  (+s, (e, l)) = h
  one.at(a, kd, X, s, {vs => K.Kd(c, kd, vs, g) : List<&2, K.Sh> -> Data}, e, Mo.mono(c, kd, [w], [s], g, (l, Unit{}), k))

def cut.three(+a: Cd.Atom, +b: Cd.Atom, +d: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +u: K.Sh, +v: K.Sh, +w: K.Sh, +g: Bool,
  ha: O.Sees(a, kd, X, u), hb: O.Sees(b, kd, X, v), hc: O.Sees(d, kd, X, w), k: K.Kd(c, kd, [u, v, w], g)) -> K.Kd(Cd.Code.cut{[a, b, d], c}, kd, X, g):
  (+r, (e, l)) = ha
  (+s, (f, m)) = hb
  (+t, (i, n)) = hc
  three.at(a, b, d, kd, X, r, s, t, {vs => K.Kd(c, kd, vs, g) : List<&2, K.Sh> -> Data}, e, f, i, Mo.mono(c, kd, [u, v, w], [r, s, t], g, (l, (m, (n, Unit{}))), k))

def enter.kd(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +s: List<&2, Bool>, +g: Bool,
  ha: O.Sees(a, kd, X, M.Wk(s)), hp: Pv(ps, me, kd, X, p), k: K.Kd(c, kd, Env(s, ps, me), g)) -> K.Kd(Nv.Code.enter(ps, me, a, p, c), kd, X, g):
  match ps me:
    case Nil{} None{}:
      cut.one(a, c, kd, X, M.Wk(s), g, ha, k)
    case Nil{} Some{_}:
      (hq, hz) = hp
      cut.three(a, p, Nv.Atom.all(), c, kd, X, M.Wk(s), K.Sh.list{0n}, K.Sh.list{1n}, g, ha, hq, hz, k)
    case Con{+d, +rest} +m:
      (hq, hz) = hp
      cut.three(a, p, Nv.Atom.all(), c, kd, X, M.Wk(s), K.Sh.list{cnt(Con{d, rest})}, K.Sh.list{all(m)}, g, ha, hq, hz, k)

def ops.enter(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>, +X1: List<&2, K.Sh>, +s: List<&2, Bool>, +g: Bool,
  t: O.Tr(kd, X0, X1, o, M.Wk(s)), hp: Pv(ps, me, kd, X1, p), k: K.Kd(c, kd, Env(s, ps, me), g)) -> K.Kd(Nv.Ops.enter(me, o, ps, p, c), kd, X0, g):
  match o:
    case Nv.Ops{+ops, +a, n}:
      (+X, (he, (hx, (ha, hn)))) = t
      O.ex.kd(ops, kd, X0, X, Nv.Code.enter(ps, me, a, p, c), g, he, enter.kd(ps, me, a, p, c, kd, X, s, g, ha, pv.ext(ps, me, kd, X1, X, p, hx, hp), k))

# e: the list with the variables of a and of b
def trim.kd(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +g: Bool,
  he: O.As(e, kd, X, M.Wk(Nv.Mask.or(a, b))), hn: {K.Shs.length(X) == n : Nat}, hp: Pv(ps, me, kd, X, p), k: K.Kd(c, kd, Env(a, ps, me), g)) -> K.Kd(Nv.Code.trim(me, a, b, e, n, ps, p, c), kd, X, g):
  ops.enter(ps, me, Nv.Ops.trim(a, b, e, n, Nil{}), p, c, kd, X, X, a, g, O.tr.trim(a, b, kd, e, n, Nil{}, X, X, {==}, hn, he), hp, k)

# the same for the part b
def as.comm(-e: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, +a: List<&2, Bool>, +b: List<&2, Bool>, h: O.As(e, kd, X, M.Wk(Nv.Mask.or(a, b)))) -> O.As(e, kd, X, M.Wk(Nv.Mask.or(b, a))):
  %M.or.comm(a, b) : O.As(e, kd, X, M.Wk(_))
  h

# Frames
# ------

def wait.held(+f: Cd.Code, -c2: Cd.Code, -x: Cd.Atom, +kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, +g: Bool, +w: Bool, +u: K.Sh, -z: K.Sh, e: O.As(x, kd, X, z),
  h: Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(Some{z}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(u, h))>, gf: {Ps.Code.gives(f) == g : Bool}, kf: K.Kd(f, kd, [u, K.Sh.first(w)], g), kc: K.Kd(c2, kd, X, w)) ->
  K.With(K.Atoms.held([x], kd, X), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, X, w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g))):
  (+y, (i, l)) = h
  one.held(x, kd, X, z, y, vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, X, w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g)), e, i,
    (gf, (kc, Mo.mono(f, kd, [u, K.Sh.first(w)], [y, K.Sh.first(w)], g, (l, (L.le.refl(K.Sh.first(w)), Unit{})), kf))))

# a frame that captures one list
def wait.push(+a: List<&2, Bool>, +f: Cd.Code, +c2: Cd.Code, +x: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +g: Bool, +w: Bool, +ga: K.True(M.good(a)), hx: O.Sees(x, kd, X, M.Wk(a)),
  gf: {Ps.Code.gives(f) == g : Bool}, gc: {Ps.Code.gives(c2) == w : Bool}, kf: K.Kd(f, kd, [M.Wk(a), K.Sh.first(w)], g), kc: K.Kd(c2, kd, X, w)) -> K.Kd(Cd.Code.push{f, [x], c2}, kd, X, g):
  (+z, (+e, l)) = hx
  %Equal.sym(Bool, Ps.Code.gives(c2), w, gc) : K.With(K.Atoms.held([x], kd, X), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, X, _), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(_)]), g)))
  wait.held(f, c2, x, kd, X, g, w, M.Wk(a), z, e, M.held.wk(a, z, ga, l), gf, kf, kc)

def wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +w: Bool, ga: K.True(M.good(a)),
  t: O.Tr(kd, E1(Nv.Mask.or(a, b)), E1(Nv.Mask.or(a, b)), o, M.Wk(a)), gf: {Ps.Code.gives(f) == g : Bool}, gc: {Ps.Code.gives(c) == w : Bool}, kf: K.Kd(f, kd, [M.Wk(a), K.Sh.first(w)], g), kc: K.Kd(c, kd, E1(b), w)) ->
  K.Kd(Nv.Code.wait.of(o, a, b, f, c), kd, E1(Nv.Mask.or(a, b)), g):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, (he, (+hx, (ha, hn)))) = t
      +X0 = E1(Nv.Mask.or(a, b))
      +c2 = Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)
      O.ex.kd(ops, kd, X0, X, Cd.Code.push{f, [x], c2}, g, he,
        wait.push(a, f, c2, x, kd, X, g, w, ga, ha, gf, Equal.trans(Bool, Ps.Code.gives(c2), Ps.Code.gives(c), w, gives.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c), gc), kf,
          trim.kd(Nil{}, None{}, b, a, Nv.Atom.e(), n, Nv.Atom.p(), c, kd, X, w, as.comm(Nv.Atom.e(), kd, X, a, b, O.as.ext(Nv.Atom.e(), kd, X0, X, M.Wk(Nv.Mask.or(a, b)), hx, {==})), hn, Unit{}, kc)))

# LEMMA: c, then the frame f, which waits for a list (w) or a term
def wait.kd(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +w: Bool, ga: K.True(M.good(a)),
  gf: {Ps.Code.gives(f) == g : Bool}, gc: {Ps.Code.gives(c) == w : Bool}, kf: K.Kd(f, kd, [M.Wk(a), K.Sh.first(w)], g), kc: K.Kd(c, kd, E1(b), w)) -> K.Kd(Nv.Code.wait(a, b, f, c), kd, E1(Nv.Mask.or(a, b)), g):
  +X = E1(Nv.Mask.or(a, b))
  wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, kd, g, w, ga, O.tr.trim(a, b, kd, Nv.Atom.e(), 1n, Nil{}, X, X, {==}, {==}, {==}), gf, gc, kf, kc)

# the same with the masks the other way round
def wait.kd2(+a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +kd: List<&2, Cd.Def>, +g: Bool, +w: Bool, ga: K.True(M.good(a)),
  gf: {Ps.Code.gives(f) == g : Bool}, gc: {Ps.Code.gives(c) == w : Bool}, kf: K.Kd(f, kd, [M.Wk(a), K.Sh.first(w)], g), kc: K.Kd(c, kd, E1(b), w)) -> K.Kd(Nv.Code.wait(a, b, f, c), kd, E1(Nv.Mask.or(b, a)), g):
  %M.or.comm(a, b) : K.Kd(Nv.Code.wait(a, b, f, c), kd, E1(_), g)
  wait.kd(a, b, f, c, kd, g, w, ga, gf, gc, kf, kc)
