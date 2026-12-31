# flat: the shapes in the codes of a term
# =======================================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_ops.bend as O
import ./run_codes.bend as C

# the code c of a term fits an environment of the shapes X
def Fits(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>) -> Data:
  K.P2(K.False(Ps.Code.gives(c)), K.Kd(c, kd, X, False{}))

# the code a of the arguments of the call p gives a list, when there are any
def SpineK(p: Nv.Spine, -a: Cd.Code, -s: List<&2, Bool>, -kd: List<&2, Cd.Def>) -> Data:
  match p:
    case Nv.Spine.none{}:
      Unit
    case Nv.Spine.of{_, Nil{}, _}:
      {s == Nil{} : List<&2, Bool>}
    case Nv.Spine.of{_, Con{_, _}, _}:
      K.P2(K.True(Ps.Code.gives(a)), K.Kd(a, kd, C.E1(s), True{}))

# the codes of a term with the pending arguments ps fit
def OutK(o: Nv.Out, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  match o:
    case Nv.Out{s, c, r, a, p}:
      K.P4(K.True(M.good(s)), Fits(c, kd, C.Env(s, ps, me)), Fits(r, kd, C.Env(s, ps, me)), SpineK(p, a, s, kd))

# Values, and codes that run
# --------------------------

def value.k(-s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, g: K.True(M.good(s)), +k: Fits(c, kd, C.Env(s, ps, me))) -> OutK(Nv.Out.value(s, c), kd, ps, me):
  (g, (k, (k, Unit{})))

# the thunk of a code that runs captures its environment list
def thunk.of(+s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, h: Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(Some{M.Wk(s)}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(M.Wk(s), h))>, k: Fits(c, kd, C.E1(s))) ->
  K.Kd(Cd.Code.exp{c, [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, kd, C.E1(s), False{}):
  (+y, (i, l)) = h
  (gc, kc) = k
  C.one.held(Nv.Atom.e(), kd, C.E1(s), M.Wk(s), y, vs => K.P4({False{} == False{} : Bool}, K.Last(Cd.Code.ret{Cd.Atom.loc{1n}}, 1n), K.False(Ps.Code.gives(c)), K.Kd(c, kd, vs, False{})), {==}, i,
    ({==}, ({==}, (gc, Mo.mono(c, kd, [M.Wk(s)], [y], False{}, (l, Unit{}), kc)))))

def thunk.k(+s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, g: K.True(M.good(s)), k: Fits(c, kd, C.E1(s))) -> Fits(Cd.Code.exp{c, [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, kd, C.E1(s)):
  ({==}, thunk.of(s, c, kd, M.held.wk(s, M.Wk(s), g, L.le.refl(M.Wk(s))), k))

def run.k(+s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +g: K.True(M.good(s)), +k: Fits(c, kd, C.E1(s))) -> OutK(Nv.Out.run(s, c), kd, Nil{}, None{}):
  (g, (k, (thunk.k(s, c, kd, g, k), Unit{})))

def call.k(+s: List<&2, Bool>, +c: Cd.Code, -a: Cd.Code, -p: Nv.Spine, +kd: List<&2, Cd.Def>, +g: K.True(M.good(s)), +k: Fits(c, kd, C.E1(s)), ka: SpineK(p, a, s, kd)) -> OutK(Nv.Out.call(s, c, a, p), kd, Nil{}, None{}):
  (g, (k, (thunk.k(s, c, kd, g, k), ka)))

# Arguments
# ---------

# the arguments ps are no fields
def Plain(ps: List<&2, Nv.Pend>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nv.Pend.arg{_}, rest}:
      Plain(rest)
    case Con{Nv.Pend.two{_}, rest}:
      Plain(rest)
    case Con{Nv.Pend.field{_}, _}:
      Empty
    case Con{Nv.Pend.fields{_, _}, _}:
      Empty

def plain.args(ps: List<&2, Nv.Pend>, h: Plain(ps)) -> Plain(Nv.Pend.args(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nv.Pend.arg{_}, _}:
      h
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.field{+t}, +rest}:
      Empty.absurd(Plain(Con{Nv.Pend.field{t}, rest}), h)
    case Con{Nv.Pend.fields{+n, +t}, +rest}:
      Empty.absurd(Plain(Con{Nv.Pend.fields{n, t}, rest}), h)

# a pair in one entry, as the two arguments that it is
def two.size(rest: List<&2, Nv.Pend>, -t: Bool) -> L.Le(K.Sh.list{C.cnt(Con{Nv.Pend.arg{t}, rest})}, K.Sh.con{K.Sh.lab{Cd.Name.quan(False{})}, K.Sh.con{K.Sh.term{}, K.Sh.list{Ps.Nat.less(C.cnt(Con{Nv.Pend.two{t}, rest}))}}}):
  match rest:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{+d, +r}:
      ({==}, ({==}, W.le.refl(C.cnt(Con{d, r}))))

def tr.two(+t: Bool, +rest: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>,
  he: O.Ex(ops, kd, X0, X), +hn: {K.Shs.length(X) == n : Nat}, hp: O.As(p, kd, X, K.Sh.list{C.cnt(Con{Nv.Pend.two{t}, rest})})) ->
  O.Tr(kd, X0, X, Nv.Pend.args.ops(Con{Nv.Pend.two{t}, rest}, p, n, ops), K.Sh.list{2n+C.cnt(Con{Nv.Pend.arg{t}, rest})}):
  +k = C.cnt(Con{Nv.Pend.two{t}, rest})
  +T = {K.Sh.term{} : K.Sh}
  +S1 = {K.Sh.list{Ps.Nat.less(k)} : K.Sh}
  +S5 = {K.Sh.con{T, S1} : K.Sh}
  +S6 = {K.Sh.con{K.Sh.lab{Cd.Name.quan(False{})}, S5} : K.Sh}
  +S7 = {K.Sh.con{T, S6} : K.Sh}
  +S8 = {K.Sh.con{T, S7} : K.Sh}
  +V1 = {[T, S1] : List<&2, K.Sh>}
  +V2 = {[T, S1, T, T, T] : List<&2, K.Sh>}
  +V5 = {[T, S1, T, T, T, S5] : List<&2, K.Sh>}
  +V6 = {[T, S1, T, T, T, S5, S6] : List<&2, K.Sh>}
  +V7 = {[T, S1, T, T, T, S5, S6, S7] : List<&2, K.Sh>}
  +V8 = {[T, S1, T, T, T, S5, S6, S7, S8] : List<&2, K.Sh>}
  +e1 = {(X, (he, (k, (hp, {==})))) : O.Ex(Con{Nv.Op.open{p}, ops}, kd, X0, K.Shs.append(X, V1))}
  +e2 = {(K.Shs.append(X, V1), (e1, (O.at.new(X, V1, 0n, n, T, hn, {==}), O.app.assoc(X, V1, K.Shs.terms(3n))))) : O.Ex(Con{Nv.Op.unpair{Cd.Atom.loc{n}}, Con{Nv.Op.open{p}, ops}}, kd, X0, K.Shs.append(X, V2))}
  +o3 = {Con{Nv.Op.con{Cd.Atom.loc{4n+n}, Cd.Atom.loc{1n+n}}, Con{Nv.Op.unpair{Cd.Atom.loc{n}}, Con{Nv.Op.open{p}, ops}}} : List<&2, Nv.Op>}
  +e3 = {(K.Shs.append(X, V2), (e2, (T, (S1, ((O.at.new(X, V2, 4n, n, T, hn, {==}), {==}), (O.at.new(X, V2, 1n, n, S1, hn, {==}), ({==}, O.app.assoc(X, V2, [S5])))))))) : O.Ex(o3, kd, X0, K.Shs.append(X, V5))}
  +o4 = {Con{Nv.Op.con{Nv.Atom.flag(False{}), Cd.Atom.loc{5n+n}}, o3} : List<&2, Nv.Op>}
  +e4 = {(K.Shs.append(X, V5), (e3, (K.Sh.lab{Cd.Name.quan(False{})}, (S5, (({==}, {==}), (O.at.new(X, V5, 5n, n, S5, hn, {==}), ({==}, O.app.assoc(X, V5, [S6])))))))) : O.Ex(o4, kd, X0, K.Shs.append(X, V6))}
  +o5 = {Con{Nv.Op.con{Cd.Atom.loc{3n+n}, Cd.Atom.loc{6n+n}}, o4} : List<&2, Nv.Op>}
  +e5 = {(K.Shs.append(X, V6), (e4, (T, (S6, ((O.at.new(X, V6, 3n, n, T, hn, {==}), {==}), (O.at.new(X, V6, 6n, n, S6, hn, {==}), ({==}, O.app.assoc(X, V6, [S7])))))))) : O.Ex(o5, kd, X0, K.Shs.append(X, V7))}
  (K.Shs.append(X, V8), ((K.Shs.append(X, V7), (e5, (T, (S7, ((O.at.new(X, V7, 2n, n, T, hn, {==}), {==}), (O.at.new(X, V7, 7n, n, S7, hn, {==}), ({==}, O.app.assoc(X, V7, [S8])))))))),
    ((V8, {==}), ((S8, (O.at.new(X, V8, 8n, n, S8, hn, {==}), ({==}, ({==}, two.size(rest, t))))), O.len.app(X, V8, n, hn)))))

# the pending list of the arguments ps, with no pair in one entry
def tr.args(ps: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +X0: List<&2, K.Sh>, +X: List<&2, K.Sh>,
  he: O.Ex(ops, kd, X0, X), hn: {K.Shs.length(X) == n : Nat}, hp: O.As(p, kd, X, K.Sh.list{C.cnt(ps)})) -> O.Tr(kd, X0, X, Nv.Pend.args.ops(ps, p, n, ops), K.Sh.list{C.cnt(Nv.Pend.args(ps))}):
  match ps:
    case Nil{}:
      (X, (he, (O.ext.refl(X), ((K.Sh.list{0n}, (hp, {==})), hn))))
    case Con{Nv.Pend.arg{+t}, +rest}:
      (X, (he, (O.ext.refl(X), ((K.Sh.list{C.cnt(Con{Nv.Pend.arg{t}, rest})}, (hp, W.le.refl(C.cnt(Con{Nv.Pend.arg{t}, rest})))), hn))))
    case Con{Nv.Pend.two{+t}, +rest}:
      tr.two(t, rest, kd, p, n, ops, X0, X, he, hn, hp)
    case Con{Nv.Pend.field{+t}, +rest}:
      (X, (he, (O.ext.refl(X), ((K.Sh.list{C.cnt(Con{Nv.Pend.field{t}, rest})}, (hp, W.le.refl(C.cnt(Con{Nv.Pend.field{t}, rest})))), hn))))
    case Con{Nv.Pend.fields{+m, +t}, +rest}:
      (X, (he, (O.ext.refl(X), ((K.Sh.list{C.cnt(Con{Nv.Pend.fields{m, t}, rest})}, (hp, W.le.refl(C.cnt(Con{Nv.Pend.fields{m, t}, rest})))), hn))))

# Terms that take no argument apart
# ---------------------------------

# arguments that wait are a list with a value
def args.some(d: Nv.Pend, rest: List<&2, Nv.Pend>, h: Plain(Con{d, rest})) -> W.Le(1n, C.cnt(Nv.Pend.args(Con{d, rest}))):
  match d rest:
    case Nv.Pend.arg{_} Nil{}:
      {==}
    case Nv.Pend.arg{_} Con{+e, +r}:
      W.le.zero(1n+C.cnt(Con{e, r}))
    case Nv.Pend.two{+t} +r:
      W.le.zero(1n+C.cnt(Con{Nv.Pend.arg{t}, r}))
    case Nv.Pend.field{+t} +r:
      Empty.absurd(W.Le(1n, C.cnt(Con{Nv.Pend.field{t}, r})), h)
    case Nv.Pend.fields{+n, +t} +r:
      Empty.absurd(W.Le(1n, C.cnt(Con{Nv.Pend.fields{n, t}, r})), h)

def leaf.push(+t: Bool, +c: Cd.Code, +p: Cd.Atom, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +s: List<&2, Bool>, +m: Nat, +hm: W.Le(1n, m), hp: O.Sees(p, kd, X, K.Sh.list{m}), he: O.Sees(Nv.Atom.e(), kd, X, M.Wk(s)), k: Fits(c, kd, C.E1(s))) ->
  K.Kd(Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, kd, X, False{}):
  (+z, (+e, l)) = hp
  (+gc, kc) = k
  +f = {Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
  +c2 = {Cd.Code.cut{[Nv.Atom.e()], c} : Cd.Code}
  (Equal.sym(Bool, Ps.Code.gives(c), False{}, gc), (%Equal.sym(Bool, Ps.Code.gives(c), False{}, gc) : K.With(K.Atoms.held([p], kd, X), vs => K.P3({Ps.Code.gives(f) == False{} : Bool}, K.Kd(c2, kd, X, _), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(_)]), False{})));
    C.wait.held(f, c2, p, kd, X, False{}, False{}, K.Sh.list{m}, z, e, M.held.some(m, z, hm, l), {==}, ({==}, ({==}, {==})), C.cut.one(Nv.Atom.e(), c, kd, X, M.Wk(s), False{}, he, kc))))

def leaf.of(o: Nv.Ops, +t: Bool, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X0: List<&2, K.Sh>, +s: List<&2, Bool>, +m: Nat, hm: W.Le(1n, m), h: O.Tr(kd, X0, X0, o, K.Sh.list{m}), he: O.As(Nv.Atom.e(), kd, X0, M.Wk(s)), k: Fits(c, kd, C.E1(s))) ->
  Fits(Nv.Pend.leaf.of(o, t, c), kd, X0):
  match o:
    case Nv.Ops{+ops, +p, n}:
      (+X, (hx, (+x, (ha, hn)))) = h
      +d = {Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}} : Cd.Code}
      (C.gives.ops(ops, d, Unit{}), O.ex.kd(ops, kd, X0, X, d, False{}, hx, leaf.push(t, c, p, kd, X, s, m, hm, ha, (M.Wk(s), (O.as.ext(Nv.Atom.e(), kd, X0, X, M.Wk(s), x, he), L.le.refl(M.Wk(s)))), k)))

def leaf.kd(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +s: List<&2, Bool>, h: Plain(ps), k: Fits(c, kd, C.E1(s))) -> Fits(Nv.Pend.leaf(ps, me, c), kd, C.Env(s, ps, me)):
  match ps me:
    case Nil{} None{}:
      k
    case Nil{} Some{+n}:
      (gc, kc) = k
      (gc, C.cut.one(Nv.Atom.e(), c, kd, C.E3(s, Nil{}, Some{n}), M.Wk(s), False{}, (M.Wk(s), ({==}, L.le.refl(M.Wk(s)))), kc))
    case Con{+d, +rest} +m:
      +X = C.E3(s, Con{d, rest}, m)
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, kd, X, s, C.cnt(Nv.Pend.args(Con{d, rest})), args.some(d, rest, h),
        tr.args(Con{d, rest}, kd, Nv.Atom.p(), 3n, Nil{}, X, X, {==}, {==}, {==}), {==}, k)

def leaf.with(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out, +kd: List<&2, Cd.Def>, hp: Plain(ps), h: OutK(o, kd, Nil{}, None{})) -> OutK(Nv.Out.leaf.with(ps, me, o), kd, ps, me):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (g, (k, _)) = h
      value.k(s, Nv.Pend.leaf(ps, me, c), kd, ps, me, g, leaf.kd(ps, me, c, kd, s, hp, k))

# LEMMA: a term that takes no argument apart, with the arguments ps
def leaf.k(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out, +kd: List<&2, Cd.Def>, hp: Plain(ps), h: OutK(o, kd, Nil{}, None{})) -> OutK(Nv.Out.leaf(ps, me, o), kd, ps, me):
  match ps me:
    case Nil{} None{}:
      h
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, kd, hp, h)
    case Con{+d, +rest} +m:
      leaf.with(Con{d, rest}, m, o, kd, hp, h)

# Terms that take an argument
# ---------------------------

# the def me, if any, is a function
def IsFun(me: Maybe<&2, List<&2, Word(8n)>>, -kd: List<&2, Cd.Def>) -> Data:
  match me:
    case Some{k}:
      K.True(K.Def.is_fun(Cd.Def.find(kd, k)))
    case None{}:
      Unit

def fun.clo(+dead: Bool, +c: Cd.Code, +kd: List<&2, Cd.Def>, +s: List<&2, Bool>, h: Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(Some{M.Wk(s)}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(M.Wk(s), h))>,
  k: Fits(c, kd, C.E3(s, [Nv.Pend.arg{False{}}], None{}))) -> K.Kd(Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, kd, C.E1(s), False{}):
  (+y, (i, l)) = h
  (gc, kc) = k
  +N0 = {K.Sh.nil{} : K.Sh}
  +S = {K.Sh.con{K.Sh.lab{Cd.Name.quan(dead)}, K.Sh.con{K.Sh.term{}, N0}} : K.Sh}
  C.one.held(Nv.Atom.e(), kd, C.E1(s), M.Wk(s), y, vs => K.P4({False{} == False{} : Bool}, K.Last(Cd.Code.ret{Cd.Atom.loc{1n}}, 1n), K.False(Ps.Code.gives(Nv.Fun.code(dead, c))), K.Kd(Nv.Fun.code(dead, c), kd, K.Shs.append(vs, [K.Sh.term{}]), False{})), {==}, i,
    ({==}, ({==}, (gc, ({==}, ({==}, ({==}, ({==}, Mo.mono(c, kd, C.E3(s, [Nv.Pend.arg{False{}}], None{}), [y, S, N0], False{}, (l, (({==}, ({==}, {==})), ({==}, Unit{}))), kc)))))))))

# LEMMA: a term that takes an argument, from the code of its body
def fun.k(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, hm: IsFun(me, kd), +hs: K.True(M.good(s)), k: Fits(c, kd, C.Env(s, Nv.Pend.some(ps), me))) ->
  OutK(Nv.Fun.out(ps, me, dead, s, c), kd, ps, me):
  match ps me:
    case Nil{} None{}:
      value.k(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, kd, Nil{}, None{}, hs, ({==}, fun.clo(dead, c, kd, s, M.held.wk(s, M.Wk(s), hs, L.le.refl(M.Wk(s))), k)))
    case Nil{} Some{+n}:
      (gc, kc) = k
      value.k(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{n, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, kd, Nil{}, Some{n}, hs, ({==}, (kc, ({==}, (hm, ({==}, {==}))))))
    case Con{+d, +rest} +m:
      value.k(s, c, kd, Con{d, rest}, m, hs, k)
