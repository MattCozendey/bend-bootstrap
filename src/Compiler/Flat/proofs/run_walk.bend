# flat: the shapes in the code of a def that is no function
# =========================================================
#
# The walk of its body takes only variables that no binder has, and it ends before it needs
# an argument. So its code comes to a stuck test, or to a term that takes no argument apart,
# before the place where a function would wait for its first argument.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/mask.bend as Mk
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L
import ./run_mono.bend as Mo
import ./run_mask.bend as M
import ./run_ops.bend as O
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_nodes.bend as N
import ./run_apps.bend as A
import ./run_terms.bend as Te
import ./run_term.bend as T
import ./run_known.bend as Kn

# A pair that is a stuck value
# ----------------------------
#
# Each term that gets the components of such a pair is stuck before it uses one.

def Bl(o: Nv.Out, kd: List<&2, Cd.Def>, X: K.Sh, Z: K.Sh) -> Data:
  match o:
    case Nv.Out{s, c, _, _, _}:
      K.Kd(c, kd, [M.Wk(s), K.Sh.con{K.Sh.bad{}, X}, Z], False{})

def leaf.bl(o: Nv.Out, -k: List<&2, Word(8n)>, -t: Bool, -rest: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: K.Sh, -Z: K.Sh) -> Bl(Nv.Out.leaf(Con{Nv.Pend.two{t}, rest}, Some{k}, o), kd, X, Z):
  match o:
    case Nv.Out{_, _, _, _, _}:
      Unit{}

def lam.bl(b: Nv.Out, -k: List<&2, Word(8n)>, -q: Bk.Quan, -t: Bool, -rest: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: K.Sh, -Z: K.Sh) -> Bl(Nv.Lam.out(Some{k}, Con{Nv.Pend.two{t}, rest}, q, b), kd, X, Z):
  match b:
    case Nv.Out{_, _, _, _, _}:
      Unit{}

def prj.bl(h: Nv.Out, -k: List<&2, Word(8n)>, -t: Bool, -rest: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: K.Sh, -Z: K.Sh) -> Bl(Nv.Prj.out(Some{k}, Con{Nv.Pend.two{t}, rest}, h), kd, X, Z):
  match h:
    case Nv.Out{_, _, _, _, _}:
      Unit{}

def mat.few(few: Bool, -n: Nat, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -t: Bool, -rest: List<&2, Nv.Pend>, -sh: List<&2, Bool>, -ch: Cd.Code, -sm: List<&2, Bool>, -cm: Cd.Code, -kd: List<&2, Cd.Def>, -E: K.Sh, -X: K.Sh, -Z: K.Sh) ->
  K.Kd(Nv.Mat.code(Some{k}, Nv.Mat.mode.case(few, n), j, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), kd, [E, K.Sh.con{K.Sh.bad{}, X}, Z], False{}):
  match few:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def mat.bl(h: Nv.Out, m: Nv.Out, nf: Maybe<&2, Nat>, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -t: Bool, -rest: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: K.Sh, -Z: K.Sh) ->
  Bl(Nv.Mat.out(Some{k}, Con{Nv.Pend.two{t}, rest}, Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, nf), j, h, m), kd, X, Z):
  match h m nf:
    case Nv.Out{sh, ch, _, _, _} Nv.Out{sm, cm, _, _, _} Some{+n}:
      mat.few(Nat.is_lt(n, 16n), n, k, j, t, rest, sh, ch, sm, cm, kd, M.Wk(Nv.Mat.needs(Nv.Mat.mode.case(Nat.is_lt(n, 16n), n), sh, sm)), X, Z)
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _} None{}:
      Unit{}

def unpair.bad(-a: Cd.Atom, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, h: O.As(a, kd, X, K.Sh.bad{})) -> K.Kd(Cd.Code.unpair{a, c}, kd, X, False{}):
  %Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(a, kd, X), Some{K.Sh.bad{}}, h) : K.Apart(_, K.Kd(c, kd, K.Shs.append(X, K.Shs.terms(3n)), False{}))
  Unit{}

# a variable in front of such a pair: the code takes the pair apart first
def found.bl(o: Nv.Ops, +k: List<&2, Word(8n)>, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +u: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +E: K.Sh, +X: K.Sh, +Z: K.Sh,
  h: O.Tr(kd, [E, K.Sh.con{K.Sh.bad{}, X}, Z], [E, K.Sh.con{K.Sh.bad{}, X}, Z], o, K.Sh.term{})) ->
  K.Kd(Nv.Call.arg.found(Some{k}, o, dead, s, v, u, Con{Nv.Pend.two{t}, rest}, c), kd, [E, K.Sh.con{K.Sh.bad{}, X}, Z], False{}):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+Y, (he, (+y, (_, hn)))) = h
      +X0 = {[E, K.Sh.con{K.Sh.bad{}, X}, Z] : List<&2, K.Sh>}
      +V = {[K.Sh.bad{}, X] : List<&2, K.Sh>}
      +c2 = Nv.Code.trim(Some{k}, s, v, Nv.Atom.e(), 11n+n, Con{Nv.Pend.arg{u}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}}, Cd.Atom.loc{10n+n}, c)
      +d = {Cd.Code.con{Cd.Atom.loc{4n+n}, Cd.Atom.loc{1n+n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{5n+n}, Cd.Code.con{Cd.Atom.loc{3n+n}, Cd.Atom.loc{6n+n}, Cd.Code.con{Cd.Atom.loc{2n+n}, Cd.Atom.loc{7n+n},
        Cd.Code.con{x, Cd.Atom.loc{8n+n}, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{9n+n}, c2}}}}}} : Cd.Code}
      O.ex.kd(ops, kd, X0, Y, Cd.Code.open{Nv.Atom.p(), Cd.Code.unpair{Cd.Atom.loc{n}, d}}, False{}, he,
        Kn.open.kd(Nv.Atom.p(), Cd.Code.unpair{Cd.Atom.loc{n}, d}, kd, Y, K.Shs.append(Y, V), False{}, K.Sh.bad{}, X, O.as.ext(Nv.Atom.p(), kd, X0, Y, K.Sh.con{K.Sh.bad{}, X}, y, {==}), {==},
          unpair.bad(Cd.Atom.loc{n}, d, kd, K.Shs.append(Y, V), O.at.new(Y, V, 0n, n, K.Sh.bad{}, hn, {==}))))

def arg.bl(v: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, +dead: Bool, +s: List<&2, Bool>, +u: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: K.Sh, +Z: K.Sh) ->
  K.Kd(Nv.Call.arg.code(Some{k}, v, dead, s, u, Con{Nv.Pend.two{t}, rest}, c), kd, [M.Wk(Nv.Call.arg.needs(v, s)), K.Sh.con{K.Sh.bad{}, X}, Z], False{}):
  match v:
    case Some{+i}:
      +m = Nv.Mask.or(s, Nv.Mask.one(i))
      +X0 = {[M.Wk(m), K.Sh.con{K.Sh.bad{}, X}, Z] : List<&2, K.Sh>}
      found.bl(Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), k, dead, s, Nv.Mask.one(i), u, t, rest, c, kd, M.Wk(m), X, Z,
        O.tr.entry(Nv.Mask.rank(s, i), kd, Nv.Atom.e(), 3n, Nil{}, X0, X0, M.count(m), {==}, {==}, Equal.cong(K.Sh, Maybe<&2, K.Sh>, w => Some{w}, M.Wk(m), K.Sh.list{M.count(m)}, A.wk.var(s, i))))
    case None{}:
      +X0 = {[M.Wk(s), K.Sh.con{K.Sh.bad{}, X}, Z] : List<&2, K.Sh>}
      found.bl(Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, k, dead, s, Nil{}, u, t, rest, c, kd, M.Wk(s), X, Z, (X0, ({==}, (O.ext.refl(X0), ((K.Sh.bad{}, ({==}, Unit{})), {==})))))

def app.bl(o: Nv.Call, f: Nv.Out, x: Nv.Out, +k: List<&2, Word(8n)>, +dead: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X: K.Sh, +Z: K.Sh) -> Bl(Nv.App.out(Some{k}, o, dead, Con{Nv.Pend.two{t}, rest}, f, x), kd, X, Z):
  match o f:
    case Nv.Call.arg{+v, +u} Nv.Out{+s, +c, _, _, _}:
      arg.bl(v, k, dead, s, u, t, rest, c, kd, X, Z)
    case Nv.Call.run{} Nv.Out{sf, cf, _, af, p}:
      match x:
        case Nv.Out{sx, cx, rx, _, _}:
          leaf.bl(Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), k, t, rest, kd, X, Z)

# LEMMA: the code of any term with a stuck pair in front
def pair.bl(+sg: Nm.Trie<Nv.Sig>, h: Bk.Term, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +hd: Maybe<&2, Bool>, +t: Bool, +rest: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +X: K.Sh, +Z: K.Sh) ->
  Bl(Nv.Term.out(sg, h, tn, Some{k}, hd, Con{Nv.Pend.two{t}, rest}), kd, X, Z):
  match h:
    case Bk.Term.Var{+i}:
      leaf.bl(Nv.Var.out(i, List.get(&2, Bool, tn, i)), k, t, rest, kd, X, Z)
    case Bk.Term.Ref{+k2}:
      leaf.bl(Nv.Ref.out(k2, Nm.Trie.get(Nv.Sig, k2, sg)), k, t, rest, kd, X, Z)
    case Bk.Term.Ann{+x, +T}:
      leaf.bl(Nv.Ann.out(Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.Let{+q, +v, +f}:
      leaf.bl(Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.Typ{+q}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Min{+a, +b}:
      leaf.bl(Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.All{+q, +A, +B}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Lam{+q, +b}:
      lam.bl(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Con{Nv.Pend.two{t}, rest}), tn}, Some{k}, None{}, Con{Nv.Pend.arg{t}, rest}), k, q, t, rest, kd, X, Z)
    case Bk.Term.App{+q, +f, +x}:
      +dead = Cd.Quan.is_dead(q)
      +tk = Nv.Head.takes(hd, f)
      +o = Nv.Call.mode(tk, True{}, x, tn)
      app.bl(o, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, Con{Nv.Pend.two{t}, rest})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}), k, dead, t, rest, kd, X, Z)
    case Bk.Term.Sig{+q, +A, +B}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Tup{+q, +a, +b}:
      leaf.bl(Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.Prj{+j}:
      prj.bl(Nv.Term.out(sg, j, tn, Some{k}, None{}, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}), k, t, rest, kd, X, Z)
    case Bk.Term.Enu{+ks}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Lab{+k2}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k2}}), k, t, rest, kd, X, Z)
    case Bk.Term.Mat{+k2, +j, +m}:
      +o = Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, Nv.Mat.fields(j))
      mat.bl(Nv.Term.out(sg, j, tn, Some{k}, None{}, Nv.Mat.hit(o, Con{Nv.Pend.two{t}, rest})), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(o, Con{Nv.Pend.two{t}, rest})), Nv.Mat.fields(j), k, k2, t, rest, kd, X, Z)
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{+a, +b, +T}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Rfl{}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Rwt{+j, +P, +f}:
      leaf.bl(Nv.Rwt.out(Nv.Term.out(sg, j, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)

# What the walk has
# -----------------

def IsVar(x: Bk.Term) -> Data:
  match x:
    case Bk.Term.Var{_}:
      Unit
    case _:
      Empty

# e are variables that no binder has, and so all of them are tainted
def EnvOk(e: List<&2, Bk.Term>, tn: List<&2, Bool>) -> Data:
  match e tn:
    case Nil{} Nil{}:
      Unit
    case Con{x, er} Con{True{}, tr}:
      K.P2(IsVar(x), EnvOk(er, tr))
    case _ _:
      Empty

# so are the arguments xs, and the code gets them as ps
def ArgsOk(xs: List<&2, El.Arg>, ps: List<&2, Nv.Pend>) -> Data:
  match xs ps:
    case Nil{} Nil{}:
      Unit
    case Con{El.Arg{_, x}, xr} Con{Nv.Pend.arg{True{}}, pr}:
      K.P2(IsVar(x), ArgsOk(xr, pr))
    case _ _:
      Empty

def sub.var(e: List<&2, Bk.Term>, tn: List<&2, Bool>, i: Nat, h: EnvOk(e, tn)) -> IsVar(El.Env.sub(e, i)):
  match e tn i:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +er} Nil{} +j:
      Empty.absurd(IsVar(El.Env.sub(Con{x, er}, j)), h)
    case Con{+x, +er} Con{False{}, _} +j:
      Empty.absurd(IsVar(El.Env.sub(Con{x, er}, j)), h)
    case Con{_, _} Con{True{}, _} 0n:
      (v, _) = h
      v
    case Con{_, er} Con{True{}, tr} 1n+j:
      (_, r) = h
      sub.var(er, tr, j, r)

def Tainted(t: Maybe<&2, Bool>) -> Data:
  match t:
    case Some{False{}}:
      Empty
    case _:
      Unit

def get.tainted(e: List<&2, Bk.Term>, tn: List<&2, Bool>, i: Nat, h: EnvOk(e, tn)) -> Tainted(List.get(&2, Bool, tn, i)):
  match e tn i:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{+t, +tr} +j:
      Empty.absurd(Tainted(List.get(&2, Bool, Con{t, tr}, j)), h)
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{_, _} Con{False{}, +tr} +j:
      Empty.absurd(Tainted(List.get(&2, Bool, Con{False{}, tr}, j)), h)
    case Con{_, _} Con{True{}, _} 0n:
      Unit{}
    case Con{_, er} Con{True{}, tr} 1n+j:
      (_, r) = h
      get.tainted(er, tr, j, r)

# no pair is in one entry of ps
def args.same(xs: List<&2, El.Arg>, ps: List<&2, Nv.Pend>, h: ArgsOk(xs, ps)) -> {Nv.Pend.args(ps) == ps : List<&2, Nv.Pend>}:
  match xs ps:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+p, +pr}:
      Empty.absurd({Nv.Pend.args(Con{p, pr}) == Con{p, pr} : List<&2, Nv.Pend>}, h)
    case Con{_, _} Nil{}:
      {==}
    case Con{El.Arg{_, _}, _} Con{Nv.Pend.arg{_}, _}:
      {==}
    case Con{El.Arg{_, _}, _} Con{Nv.Pend.two{+t}, +pr}:
      Empty.absurd({Nv.Pend.args(Con{Nv.Pend.two{t}, pr}) == Con{Nv.Pend.two{t}, pr} : List<&2, Nv.Pend>}, h)
    case Con{El.Arg{_, _}, _} Con{Nv.Pend.field{_}, _}:
      {==}
    case Con{El.Arg{_, _}, _} Con{Nv.Pend.fields{_, _}, _}:
      {==}

# the pending list of the arguments xs, which the code knows in full
def Pl(xs: List<&2, El.Arg>) -> K.Sh:
  match xs:
    case Nil{}:
      K.Sh.nil{}
    case Con{El.Arg{q, _}, rest}:
      K.Sh.con{K.Sh.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, K.Sh.con{K.Sh.bad{}, Pl(rest)}}

def pl.list(xs: List<&2, El.Arg>) -> K.True(K.Sh.is_list(Some{Pl(xs)})):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def pl.zero(xs: List<&2, El.Arg>) -> L.Le(K.Sh.list{0n}, Pl(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, rest}:
      ({==}, ({==}, pl.zero(rest)))

# the code of a term in the walk, with the arguments xs
def RunK(o: Nv.Out, -kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>) -> Data:
  match o:
    case Nv.Out{s, c, _, _, _}:
      Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(xs), K.Sh.nil{}])

# Terms that take no argument apart
# ---------------------------------

def leaf.run(o: Nv.Out, +k: List<&2, Word(8n)>, xs: List<&2, El.Arg>, ps: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, ha: ArgsOk(xs, ps), h: Ou.OutK(o, kd, Nil{}, None{})) -> RunK(Nv.Out.leaf(ps, Some{k}, o), kd, xs):
  match o xs ps:
    case Nv.Out{+s, +c, _, _, _} Nil{} Nil{}:
      (_, ((gc, kc), _)) = h
      (gc, C.cut.one(Nv.Atom.e(), c, kd, [Kn.Fs(M.count(s)), K.Sh.nil{}, K.Sh.nil{}], M.Wk(s), False{}, (Kn.Fs(M.count(s)), ({==}, Kn.wk.fs(s))), kc))
    case Nv.Out{+s, +c, +r, +a, +p} Nil{} Con{+d, +pr}:
      Empty.absurd(RunK(Nv.Out.leaf(Con{d, pr}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Nil{}), ha)
    case Nv.Out{+s, +c, +r, +a, +p} Con{El.Arg{+q, +x}, +xr} Nil{}:
      Empty.absurd(RunK(Nv.Out.leaf(Nil{}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Con{El.Arg{q, x}, xr}), ha)
    case Nv.Out{+s, +c, _, _, _} Con{El.Arg{+q, +x}, +xr} Con{Nv.Pend.arg{True{}}, +pr}:
      (_, (kc, _)) = h
      +P = Pl(Con{El.Arg{q, x}, xr})
      ({==}, Ou.leaf.push(True{}, c, Nv.Atom.p(), kd, [Kn.Fs(M.count(s)), P, K.Sh.nil{}], s, 1n, {==}, (P, ({==}, ({==}, ({==}, pl.zero(xr))))), (Kn.Fs(M.count(s)), ({==}, Kn.wk.fs(s))), kc))
    case Nv.Out{+s, +c, +r, +a, +p} Con{El.Arg{+q, +x}, +xr} Con{Nv.Pend.arg{False{}}, +pr}:
      Empty.absurd(RunK(Nv.Out.leaf(Con{Nv.Pend.arg{False{}}, pr}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Con{El.Arg{q, x}, xr}), ha)
    case Nv.Out{+s, +c, +r, +a, +p} Con{El.Arg{+q, +x}, +xr} Con{Nv.Pend.two{+t}, +pr}:
      Empty.absurd(RunK(Nv.Out.leaf(Con{Nv.Pend.two{t}, pr}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Con{El.Arg{q, x}, xr}), ha)
    case Nv.Out{+s, +c, +r, +a, +p} Con{El.Arg{+q, +x}, +xr} Con{Nv.Pend.field{+t}, +pr}:
      Empty.absurd(RunK(Nv.Out.leaf(Con{Nv.Pend.field{t}, pr}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Con{El.Arg{q, x}, xr}), ha)
    case Nv.Out{+s, +c, +r, +a, +p} Con{El.Arg{+q, +x}, +xr} Con{Nv.Pend.fields{+n, +t}, +pr}:
      Empty.absurd(RunK(Nv.Out.leaf(Con{Nv.Pend.fields{n, t}, pr}, Some{k}, Nv.Out{s, c, r, a, p}), kd, Con{El.Arg{q, x}, xr}), ha)

# An application of a variable
# ----------------------------

def see3(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, +s: K.Sh, h: O.As(a, kd, X, s)) -> O.Sees(a, kd, X, s):
  N.see(a, kd, X, s, h)

# c with the part a of the list e, which the code knows in full, and with the lists p and all
def trim.known(o: Nv.Ops, +k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +E: K.Sh, +P: K.Sh, +Z: K.Sh,
  h: Kn.Tr(kd, X, X, o, E), +hp: O.As(p, kd, X, P), +hz: O.As(Nv.Atom.all(), kd, X, Z), kc: K.Kd(c, kd, [E, P, Z], False{})) -> K.Kd(Nv.Ops.enter(Some{k}, o, Con{Nv.Pend.arg{True{}}, ps}, p, c), kd, X, False{}):
  match o:
    case Nv.Ops{+ops, +a, n}:
      (+Y, (he, (+y, (ha, _)))) = h
      Kn.ex.kd(ops, kd, X, Y, Cd.Code.cut{[a, p, Nv.Atom.all()], c}, False{}, he,
        C.cut.three(a, p, Nv.Atom.all(), c, kd, Y, E, P, Z, False{}, see3(a, kd, Y, E, ha), see3(p, kd, Y, P, O.as.ext(p, kd, X, Y, P, y, hp)), see3(Nv.Atom.all(), kd, Y, Z, O.as.ext(Nv.Atom.all(), kd, X, Y, Z, y, hz)), kc))

# a stuck value in front of the arguments xs, and then c, the code of the function
def enter.known(o: Nv.Ops, +k: List<&2, Word(8n)>, +q: Bk.Quan, +y0: Bk.Term, +s: List<&2, Bool>, +v: List<&2, Bool>, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, +w: List<&2, Bool>, +ew: {M.count(Nv.Mask.or(s, v)) == M.count(w) : Nat},
  h: Kn.Tr(kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], o, K.Sh.bad{}), kc: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(Con{El.Arg{q, y0}, xs}), K.Sh.nil{}])) ->
  Ou.Fits(Nv.Call.arg.enter(Some{k}, Nv.Ops{O.oo(o), Nv.Atom.p(), O.on(o)}, Cd.Quan.is_dead(q), s, v, O.oa(o), Con{Nv.Pend.arg{True{}}, ps}, c), kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}]):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, (he, (+y, (+hx, +hn)))) = h
      (gc, kc2) = kc
      +E0 = Kn.Fs(M.count(w))
      +X0 = {[E0, Pl(xs), K.Sh.nil{}] : List<&2, K.Sh>}
      +qs = {Con{Nv.Pend.arg{True{}}, ps} : List<&2, Nv.Pend>}
      +dead = Cd.Quan.is_dead(q)
      +G = {K.Sh.con{K.Sh.bad{}, Pl(xs)} : K.Sh}
      +D = {K.Sh.con{K.Sh.lab{Cd.Name.quan(dead)}, G} : K.Sh}
      +Y1 = K.Shs.append(X, [G])
      +Y2 = K.Shs.append(Y1, [D])
      +n1 = O.len.app(X, [G], n, hn)
      +c2 = Nv.Code.trim(Some{k}, s, v, Nv.Atom.e(), 2n+n, qs, Cd.Atom.loc{1n+n}, c)
      +d = {Cd.Code.con{x, Nv.Atom.p(), Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}} : Cd.Code}
      +e2 = {O.as.app(Nv.Atom.e(), kd, Y1, [D], E0, O.as.app(Nv.Atom.e(), kd, X, [G], E0, O.as.ext(Nv.Atom.e(), kd, X0, X, E0, y, {==}))) : O.As(Nv.Atom.e(), kd, Y2, E0)}
      +z2 = {O.as.app(Nv.Atom.all(), kd, Y1, [D], K.Sh.nil{}, O.as.app(Nv.Atom.all(), kd, X, [G], K.Sh.nil{}, O.as.ext(Nv.Atom.all(), kd, X0, X, K.Sh.nil{}, y, {==}))) : O.As(Nv.Atom.all(), kd, Y2, K.Sh.nil{})}
      (Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(ops, d)), Ps.Code.gives(c2), False{},
          Equal.trans(Bool, Ps.Code.gives(Nv.Ops.code(ops, d)), Ps.Code.gives(d), Ps.Code.gives(c2), C.gives.ops(ops, d, Unit{}), C.gives.con(Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2, A.trim.noret(Some{k}, s, v, 2n+n, qs, Cd.Atom.loc{1n+n}, c))),
          Equal.trans(Bool, Ps.Code.gives(c2), Ps.Code.gives(c), False{}, C.gives.trim(Some{k}, s, v, Nv.Atom.e(), 2n+n, qs, Cd.Atom.loc{1n+n}, c), gc)),
        Kn.ex.kd(ops, kd, X0, X, d, False{}, he,
          O.con.kd(x, Nv.Atom.p(), Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, kd, X, Y1, False{}, K.Sh.bad{}, Pl(xs), hx, {==}, O.as.ext(Nv.Atom.p(), kd, X0, X, Pl(xs), y, {==}), pl.list(xs), {==},
            O.con.kd(Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2, kd, Y1, Y2, False{}, K.Sh.lab{Cd.Name.quan(dead)}, G, {==}, {==}, O.at.new(X, [G], 0n, n, G, hn, {==}), {==}, {==},
              trim.known(Nv.Ops.trim(s, v, Nv.Atom.e(), 2n+n, Nil{}), k, ps, Cd.Atom.loc{1n+n}, c, kd, Y2, Kn.Fs(M.count(s)), D, K.Sh.nil{},
                Kn.tr.trim(s, v, kd, Nv.Atom.e(), 2n+n, Nil{}, Y2, Y2, {==}, O.len.app(Y1, [D], 1n+n, n1), (%Equal.sym(Nat, M.count(Nv.Mask.or(s, v)), M.count(w), ew) : O.As(Nv.Atom.e(), kd, Y2, Kn.Fs(_)); e2)),
                O.at.new(Y1, [D], 0n, 1n+n, D, n1, {==}), z2, kc2)))))

def args.none(xs: List<&2, El.Arg>, -t: Bool, -pr: List<&2, Nv.Pend>, h: ArgsOk(xs, Con{Nv.Pend.two{t}, pr})) -> Empty:
  match xs:
    case Nil{}:
      h
    case Con{El.Arg{_, _}, _}:
      h

# the arguments ps are single ones, so the code only takes the variable from its list
def found.known(o: Nv.Ops, +k: List<&2, Word(8n)>, +q: Bk.Quan, +y0: Bk.Term, +s: List<&2, Bool>, +v: List<&2, Bool>, ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, +w: List<&2, Bool>, +ew: {M.count(Nv.Mask.or(s, v)) == M.count(w) : Nat}, ha: ArgsOk(xs, ps),
  h: Kn.Tr(kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], o, K.Sh.bad{}), kc: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(Con{El.Arg{q, y0}, xs}), K.Sh.nil{}])) ->
  Ou.Fits(Nv.Call.arg.found(Some{k}, o, Cd.Quan.is_dead(q), s, v, True{}, ps, c), kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}]):
  match o ps:
    case Nv.Ops{+ops, +x, +n} Nil{}:
      enter.known(Nv.Ops{ops, x, n}, k, q, y0, s, v, Nil{}, c, kd, xs, w, ew, h, kc)
    case Nv.Ops{+ops, +x, +n} Con{Nv.Pend.arg{+t}, +pr}:
      enter.known(Nv.Ops{ops, x, n}, k, q, y0, s, v, Con{Nv.Pend.arg{t}, pr}, c, kd, xs, w, ew, h, kc)
    case Nv.Ops{+ops, +x, +n} Con{Nv.Pend.two{+t}, +pr}:
      Empty.absurd(Ou.Fits(Nv.Call.arg.found(Some{k}, Nv.Ops{ops, x, n}, Cd.Quan.is_dead(q), s, v, True{}, Con{Nv.Pend.two{t}, pr}, c), kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}]), args.none(xs, t, pr, ha))
    case Nv.Ops{+ops, +x, +n} Con{Nv.Pend.field{+t}, +pr}:
      enter.known(Nv.Ops{ops, x, n}, k, q, y0, s, v, Con{Nv.Pend.field{t}, pr}, c, kd, xs, w, ew, h, kc)
    case Nv.Ops{+ops, +x, +n} Con{Nv.Pend.fields{+j, +t}, +pr}:
      enter.known(Nv.Ops{ops, x, n}, k, q, y0, s, v, Con{Nv.Pend.fields{j, t}, pr}, c, kd, xs, w, ew, h, kc)

def code.known(v: Maybe<&2, Nat>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +y0: Bk.Term, +s: List<&2, Bool>, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, ha: ArgsOk(xs, ps),
  kc: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(Con{El.Arg{q, y0}, xs}), K.Sh.nil{}])) -> Ou.Fits(Nv.Call.arg.code(Some{k}, v, Cd.Quan.is_dead(q), s, True{}, ps, c), kd, [Kn.Fs(M.count(Nv.Call.arg.needs(v, s))), Pl(xs), K.Sh.nil{}]):
  match v:
    case Some{+i}:
      +m = Nv.Mask.or(s, Nv.Mask.one(i))
      +X = {[Kn.Fs(M.count(m)), Pl(xs), K.Sh.nil{}] : List<&2, K.Sh>}
      found.known(Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), k, q, y0, s, Nv.Mask.one(i), ps, c, kd, xs, m, {==}, ha, Kn.tr.entry(Nv.Mask.rank(s, i), M.count(m), kd, Nv.Atom.e(), 3n, Nil{}, X, X, Kn.rank.lt(s, i), {==}, {==}, {==}), kc)
    case None{}:
      +X = {[Kn.Fs(M.count(s)), Pl(xs), K.Sh.nil{}] : List<&2, K.Sh>}
      found.known(Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, k, q, y0, s, Nil{}, ps, c, kd, xs, s, Equal.cong(List<&2, Bool>, Nat, m => M.count(m), Nv.Mask.or(s, Nil{}), s, M.or.nil(s)), ha, (X, ({==}, (O.ext.refl(X), ({==}, {==})))), kc)

def value.known(ps: List<&2, Nv.Pend>, -k: List<&2, Word(8n)>, -s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, h: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(xs), K.Sh.nil{}])) -> RunK(Nv.Call.arg.out(ps, Some{k}, s, c), kd, xs):
  match ps:
    case Nil{}:
      h
    case Con{_, _}:
      h
