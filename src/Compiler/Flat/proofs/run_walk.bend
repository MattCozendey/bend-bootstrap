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
import ./run_term.bend as T
import ./run_known.bend as Kn
import ../../../Shared/proofs/split.bend as By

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

def mat.bl(h: Nv.Out, m: Nv.Out, nf: Maybe<&2, Nat>, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -t: Bool, -rest: List<&2, Nv.Pend>, -kd: List<&2, Cd.Def>, -X: K.Sh, -Z: K.Sh) ->
  Bl(Nv.Mat.out(Some{k}, Con{Nv.Pend.two{t}, rest}, Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, nf), j, h, m), kd, X, Z):
  match h m nf:
    case Nv.Out{+sh, ch, _, _, _} Nv.Out{+sm, cm, _, _, _} Some{+n}:
      By.bool.of(Nat.is_lt(n, 16n), few => K.Kd(Nv.Mat.code(Some{k}, Nv.Mat.mode.case(few, n), j, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), kd, [M.Wk(Nv.Mat.needs(Nv.Mat.mode.case(Nat.is_lt(n, 16n), n), sh, sm)), K.Sh.con{K.Sh.bad{}, X}, Z], False{}), ew => (ew, Unit{}), ew => Unit{})
    case Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _} None{}:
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
          (%Equal.sym(Maybe<&2, K.Sh>, K.Atom.sh(Cd.Atom.loc{n}, kd, K.Shs.append(Y, V)), Some{K.Sh.bad{}}, O.at.new(Y, V, 0n, n, K.Sh.bad{}, hn, {==})) : K.Apart(_, K.Kd(d, kd, K.Shs.append(K.Shs.append(Y, V), K.Shs.terms(3n)), False{})); Unit{})))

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
    case Bk.Term.Typ{_}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Min{+a, +b}:
      leaf.bl(Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.All{_, +A, +B}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Lam{+q, +b}:
      {\{Nv.Out: _ => _ => _ => _ => _ => Unit{}; \{}} : @b2: Nv.Out -> Bl(Nv.Lam.out(Some{k}, Con{Nv.Pend.two{t}, rest}, q, b2), kd, X, Z)}(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Con{Nv.Pend.two{t}, rest}), tn}, Some{k}, None{}, Con{Nv.Pend.arg{t}, rest}))
    case Bk.Term.App{+q, +f, +x}:
      +dead = Cd.Quan.is_dead(q)
      +tk = Nv.Head.takes(hd, f)
      +o = Nv.Call.mode(tk, True{}, x, tn)
      {\{Nv.Call.arg: +v3 => +u => \{Nv.Out: +s => +c => _ => _ => _ => x2 => By.maybe(Nat, v3, v2 => K.Kd(Nv.Call.arg.code(Some{k}, v2, dead, s, u, Con{Nv.Pend.two{t}, rest}, c), kd, [M.Wk(Nv.Call.arg.needs(v2, s)), K.Sh.con{K.Sh.bad{}, X}, Z], False{}), (+X0 = {[M.Wk(s), K.Sh.con{K.Sh.bad{}, X}, Z] : List<&2, K.Sh>}; found.bl(Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, k, dead, s, Nil{}, u, t, rest, c, kd, M.Wk(s), X, Z, (X0, ({==}, (O.ext.refl(X0), ((K.Sh.bad{}, ({==}, Unit{})), {==})))))), +i2 => (+m2 = Nv.Mask.or(s, Nv.Mask.one(i2)); +X0 = {[M.Wk(m2), K.Sh.con{K.Sh.bad{}, X}, Z] : List<&2, K.Sh>}; found.bl(Nv.Ops.entry(Nv.Mask.rank(s, i2), Nv.Atom.e(), 3n, Nil{}), k, dead, s, Nv.Mask.one(i2), u, t, rest, c, kd, M.Wk(m2), X, Z, O.tr.entry(Nv.Mask.rank(s, i2), kd, Nv.Atom.e(), 3n, Nil{}, X0, X0, M.count(m2), {==}, {==}, Equal.cong(K.Sh, Maybe<&2, K.Sh>, w => Some{w}, M.Wk(m2), K.Sh.list{M.count(m2)}, A.wk.var(s, i2)))))); \{}}; \{Nv.Call.run: \{Nv.Out: sf => cf => _ => af => p => \{Nv.Out: sx => cx => rx => _ => _ => leaf.bl(Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), k, t, rest, kd, X, Z); \{}}; \{}}; \{}}} : @o2: Nv.Call -> @f2: Nv.Out -> @x2: Nv.Out -> Bl(Nv.App.out(Some{k}, o2, dead, Con{Nv.Pend.two{t}, rest}, f2, x2), kd, X, Z)}(o, Nv.Term.out(sg, f, tn, Nv.Call.in_tree(o, Some{k}), Some{tk}, Nv.Call.args(o, Con{Nv.Pend.two{t}, rest})), Nv.Term.out(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Sig{_, +A, +B}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Tup{+q, +a, +b}:
      leaf.bl(Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)
    case Bk.Term.Prj{+j}:
      {\{Nv.Out: _ => _ => _ => _ => _ => Unit{}; \{}} : @h2: Nv.Out -> Bl(Nv.Prj.out(Some{k}, Con{Nv.Pend.two{t}, rest}, h2), kd, X, Z)}(Nv.Term.out(sg, j, tn, Some{k}, None{}, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}))
    case Bk.Term.Enu{_}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Lab{+k2}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k2}}), k, t, rest, kd, X, Z)
    case Bk.Term.Mat{+k2, +j, +m}:
      +o = Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, Nv.Mat.fields(j))
      mat.bl(Nv.Term.out(sg, j, tn, Some{k}, None{}, Nv.Mat.hit(o, Con{Nv.Pend.two{t}, rest})), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(o, Con{Nv.Pend.two{t}, rest})), Nv.Mat.fields(j), k, k2, t, rest, kd, X, Z)
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{_, _, +T}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Rfl{}:
      leaf.bl(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), k, t, rest, kd, X, Z)
    case Bk.Term.Rwt{+j, +P, +f}:
      leaf.bl(Nv.Rwt.out(Nv.Term.out(sg, j, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), k, t, rest, kd, X, Z)

# What the walk has
# -----------------

# the code gets the arguments xs of the walk as single ones, each of them raw
def Pn(xs: List<&2, El.Arg>) -> List<&2, Nv.Pend>:
  match xs:
    case Nil{}:
      xs
    case Con{_, rest}:
      Con{Nv.Pend.arg{True{}}, Pn(rest)}

def args.pn(xs: List<&2, El.Arg>) -> {Nv.Pend.args(Pn(xs)) == Pn(xs) : List<&2, Nv.Pend>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# each variable that has a binder in the walk is raw too
def AllRaw(tn: List<&2, Bool>) -> Data:
  match tn:
    case Nil{}:
      Unit
    case Con{True{}, rest}:
      AllRaw(rest)
    case Con{False{}, _}:
      Empty

def Raw(t: Maybe<&2, Bool>) -> Data:
  match t:
    case Some{False{}}:
      Empty
    case _:
      Unit

def get.raw(tn: List<&2, Bool>, i: Nat, h: AllRaw(tn)) -> Raw(List.get(&2, Bool, tn, i)):
  match tn i:
    case Nil{} _:
      Unit{}
    case Con{False{}, _} +j:
      Empty.absurd(Raw(List.get(&2, Bool, tn, j)), h)
    case Con{True{}, _} 0n:
      Unit{}
    case Con{True{}, tr} 1n+j:
      get.raw(tr, j, h)

# the pending list of the arguments xs, which the code knows in full
def Pl(xs: List<&2, El.Arg>) -> K.Sh:
  match xs:
    case Nil{}:
      K.Sh.nil{}
    case Con{El.Arg{q, _}, rest}:
      K.Sh.con{K.Sh.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, K.Sh.con{K.Sh.bad{}, Pl(rest)}}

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

def leaf.run(o: Nv.Out, +k: List<&2, Word(8n)>, xs: List<&2, El.Arg>, +kd: List<&2, Cd.Def>, h: Ou.OutK(o, kd, Nil{}, None{})) -> RunK(Nv.Out.leaf(Pn(xs), Some{k}, o), kd, xs):
  match o xs:
    case Nv.Out{+s, +c, _, _, _} Nil{}:
      (_, ((gc, kc), _)) = h
      (gc, C.cut.one(Nv.Atom.e(), c, kd, [Kn.Fs(M.count(s)), K.Sh.nil{}, K.Sh.nil{}], M.Wk(s), False{}, (Kn.Fs(M.count(s)), ({==}, Kn.wk.fs(s))), kc))
    case Nv.Out{+s, +c, _, _, _} Con{El.Arg{+q, +x}, +xr}:
      (_, (kc, _)) = h
      +P = Pl(xs)
      ({==}, Ou.leaf.push(True{}, c, Nv.Atom.p(), kd, [Kn.Fs(M.count(s)), P, K.Sh.nil{}], s, 1n, {==}, (P, ({==}, ({==}, ({==}, pl.zero(xr))))), (Kn.Fs(M.count(s)), ({==}, Kn.wk.fs(s))), kc))

# An application of a variable
# ----------------------------

def see3(-a: Cd.Atom, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, +s: K.Sh, h: O.As(a, kd, X, s)) -> O.Sees(a, kd, X, s):
  N.see(a, kd, X, s, h)

# c with the part a of the list e, which the code knows in full, and with the lists p and all
def trim.known(o: Nv.Ops, +k: List<&2, Word(8n)>, +ps: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sh>, +E: K.Sh, +P: K.Sh, +Z: K.Sh,
  h: Kn.Tr(kd, X, X, o, E), +hp: O.As(p, kd, X, P), +hz: O.As(Nv.Atom.all(), kd, X, Z), kc: K.Kd(c, kd, [E, P, Z], False{})) -> K.Kd(Nv.Ops.enter(Some{k}, o, Con{Nv.Pend.arg{True{}}, ps}, p, c), kd, X, False{}):
  match o:
    case Nv.Ops{+ops, +a, _}:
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
          O.con.kd(x, Nv.Atom.p(), Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}, kd, X, Y1, False{}, K.Sh.bad{}, Pl(xs), hx, {==}, O.as.ext(Nv.Atom.p(), kd, X0, X, Pl(xs), y, {==}), {\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> K.True(K.Sh.is_list(Some{Pl(xs2)}))}(xs), {==},
            O.con.kd(Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2, kd, Y1, Y2, False{}, K.Sh.lab{Cd.Name.quan(dead)}, G, {==}, {==}, O.at.new(X, [G], 0n, n, G, hn, {==}), {==}, {==},
              trim.known(Nv.Ops.trim(s, v, Nv.Atom.e(), 2n+n, Nil{}), k, ps, Cd.Atom.loc{1n+n}, c, kd, Y2, Kn.Fs(M.count(s)), D, K.Sh.nil{},
                Kn.tr.trim(s, v, kd, Nv.Atom.e(), 2n+n, Nil{}, Y2, Y2, {==}, O.len.app(Y1, [D], 1n+n, n1), (%Equal.sym(Nat, M.count(Nv.Mask.or(s, v)), M.count(w), ew) : O.As(Nv.Atom.e(), kd, Y2, Kn.Fs(_)); e2)),
                O.at.new(Y1, [D], 0n, 1n+n, D, n1, {==}), z2, kc2)))))

# the arguments ps are single ones, so the code only takes the variable from its list
def found.known(o: Nv.Ops, +k: List<&2, Word(8n)>, +q: Bk.Quan, +y0: Bk.Term, +s: List<&2, Bool>, +v: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, xs: List<&2, El.Arg>, +w: List<&2, Bool>, +ew: {M.count(Nv.Mask.or(s, v)) == M.count(w) : Nat},
  h: Kn.Tr(kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}], o, K.Sh.bad{}), kc: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(Con{El.Arg{q, y0}, xs}), K.Sh.nil{}])) ->
  Ou.Fits(Nv.Call.arg.found(Some{k}, o, Cd.Quan.is_dead(q), s, v, True{}, Pn(xs), c), kd, [Kn.Fs(M.count(w)), Pl(xs), K.Sh.nil{}]):
  match o xs:
    case Nv.Ops{+ops, +x, +n} Nil{}:
      enter.known(o, k, q, y0, s, v, xs, c, kd, xs, w, ew, h, kc)
    case Nv.Ops{+ops, +x, +n} Con{+a, +xr}:
      enter.known(o, k, q, y0, s, v, Pn(xs), c, kd, xs, w, ew, h, kc)

def value.known(ps: List<&2, Nv.Pend>, -k: List<&2, Word(8n)>, -s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, h: Ou.Fits(c, kd, [Kn.Fs(M.count(s)), Pl(xs), K.Sh.nil{}])) -> RunK(Nv.Call.arg.out(ps, Some{k}, s, c), kd, xs):
  match ps:
    case Nil{}:
      h
    case Con{_, _}:
      h

# App q f x, in the way that the code runs it
# -------------------------------------------

def var.known(+v: Maybe<&2, Nat>, +q: Bk.Quan, +y0: Bk.Term, f: Nv.Out, -x: Nv.Out, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, +h: RunK(f, kd, Con{El.Arg{q, y0}, xs})) ->
  RunK(Nv.App.out(Some{k}, Nv.Call.arg{v, True{}}, Cd.Quan.is_dead(q), Pn(xs), f, x), kd, xs):
  match f:
    case Nv.Out{+s, +c, _, _, _}:
      value.known(Pn(xs), k, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(Some{k}, v, Cd.Quan.is_dead(q), s, True{}, Pn(xs), c), kd, xs, By.maybe(Nat, v, v2 => Ou.Fits(Nv.Call.arg.code(Some{k}, v2, Cd.Quan.is_dead(q), s, True{}, Pn(xs), c), kd, [Kn.Fs(M.count(Nv.Call.arg.needs(v2, s))), Pl(xs), K.Sh.nil{}]), (+X = {[Kn.Fs(M.count(s)), Pl(xs), K.Sh.nil{}] : List<&2, K.Sh>}; found.known(Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, k, q, y0, s, Nil{}, c, kd, xs, s, Equal.cong(List<&2, Bool>, Nat, m => M.count(m), Nv.Mask.or(s, Nil{}), s, M.or.nil(s)), (X, ({==}, (O.ext.refl(X), ({==}, {==})))), h)), +i => (+m = Nv.Mask.or(s, Nv.Mask.one(i)); +X = {[Kn.Fs(M.count(m)), Pl(xs), K.Sh.nil{}] : List<&2, K.Sh>}; found.known(Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), k, q, y0, s, Nv.Mask.one(i), c, kd, xs, m, {==}, Kn.tr.entry(Nv.Mask.rank(s, i), M.count(m), kd, Nv.Atom.e(), 3n, Nil{}, X, X, Kn.rank.lt(s, i), {==}, {==}, {==}), h))))

def run.known(f: Nv.Out, x: Nv.Out, +dead: Bool, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, hf: Ou.OutK(f, kd, Nil{}, None{}), hx: Ou.OutK(x, kd, Nil{}, None{})) ->
  RunK(Nv.App.out(Some{k}, Nv.Call.run{}, dead, Pn(xs), f, x), kd, xs):
  match f x:
    case Nv.Out{+sf, +cf, +rf, +af, +p} Nv.Out{+sx, +cx, +rx, +ax, +px}:
      leaf.run(Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), k, xs, kd, A.app.k(None{}, Nv.Call.run{}, dead, Nil{}, f, x, kd, Unit{}, hf, hx))

# hd: what the caller knows of the head of t
def HdOk(hd: Maybe<&2, Bool>, -t: Bk.Term) -> Data:
  match hd:
    case None{}:
      Unit
    case Some{b}:
      {b == El.Term.takes(El.Term.head(t)) : Bool}

def arg.of(t: Maybe<&2, Bool>, +v: Nat, +q: Bk.Quan, +y0: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +f: Bk.Term, +tk: Bool, +tn: List<&2, Bool>, -x: Nv.Out, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +xs: List<&2, El.Arg>, ht: Raw(t),
  h: RunK(Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Pn(Con{El.Arg{q, y0}, xs})), kd, Con{El.Arg{q, y0}, xs})) ->
  RunK(Nv.App.out(Some{k}, Mk.cva(v, t), Cd.Quan.is_dead(q), Pn(xs), Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Mk.cva(v, t), Some{k}), Some{tk}, Nv.Call.args(Mk.cva(v, t), Pn(xs))), x), kd, xs):
  match t:
    case Some{False{}}:
      Empty.absurd(RunK(Nv.App.out(Some{k}, Nv.Call.arg{Some{v}, False{}}, Cd.Quan.is_dead(q), Pn(xs), Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{False{}}, Nv.Pend.args(Pn(xs))}), x), kd, xs), ht)
    case Some{True{}}:
      %Equal.sym(List<&2, Nv.Pend>, Nv.Pend.args(Pn(xs)), Pn(xs), args.pn(xs)) : RunK(Nv.App.out(Some{k}, Nv.Call.arg{Some{v}, True{}}, Cd.Quan.is_dead(q), Pn(xs), Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{True{}}, _}), x), kd, xs)
      var.known(Some{v}, q, y0, Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{True{}}, Pn(xs)}), x, k, kd, xs, h)
    case None{}:
      %Equal.sym(List<&2, Nv.Pend>, Nv.Pend.args(Pn(xs)), Pn(xs), args.pn(xs)) : RunK(Nv.App.out(Some{k}, Nv.Call.arg{t, True{}}, Cd.Quan.is_dead(q), Pn(xs), Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{True{}}, _}), x), kd, xs)
      var.known(t, q, y0, Nv.Term.out(sg, f, tn, Some{k}, Some{tk}, Con{Nv.Pend.arg{True{}}, Pn(xs)}), x, k, kd, xs, h)

# Terms that take the first argument
# ----------------------------------

# the body of a Lam, once its argument is bound
def bind.known(s: List<&2, Bool>, pr: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +cb: Cd.Code, +kd: List<&2, Cd.Def>, +xr: List<&2, El.Arg>, +P: K.Sh, +l: K.Sh, kc: K.Kd(cb, kd, [Kn.Fs(M.count(s)), Pl(xr), K.Sh.nil{}], False{})) ->
  K.Kd(Nv.Ops.enter(Some{k}, Nv.Ops.bind(Nv.Mask.head(s), Cd.Atom.loc{5n}, Nv.Atom.e(), 7n, Nil{}), pr, Cd.Atom.loc{6n}, cb), kd, [Kn.Fs(M.count(Nv.Mask.tail(s))), P, K.Sh.nil{}, l, K.Sh.con{K.Sh.bad{}, Pl(xr)}, K.Sh.bad{}, Pl(xr)], False{}):
  match s pr:
    case Nil{} Nil{}:
      kc
    case Nil{} Con{_, _}:
      kc
    case Con{True{}, +m} Nil{}:
      ({==}, (Kn.fs.list(M.count(m)), kc))
    case Con{True{}, +m} Con{_, _}:
      ({==}, (Kn.fs.list(M.count(m)), kc))
    case Con{False{}, _} Nil{}:
      kc
    case Con{False{}, _} Con{_, _}:
      kc

def fits.kd(-c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sh>, h: Ou.Fits(c, kd, X)) -> K.Kd(c, kd, X, False{}):
  (_, k) = h
  k

def stuck.pair(+s: List<&2, Bool>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +xr: List<&2, El.Arg>, w: K.Kd(c, kd, [M.Wk(s), K.Sh.con{K.Sh.bad{}, Pl(xr)}, K.Sh.nil{}], False{})) -> K.Kd(c, kd, [Kn.Fs(M.count(s)), K.Sh.con{K.Sh.bad{}, Pl(xr)}, K.Sh.nil{}], False{}):
  +G = {K.Sh.con{K.Sh.bad{}, Pl(xr)} : K.Sh}
  Mo.mono(c, kd, [M.Wk(s), G, K.Sh.nil{}], [Kn.Fs(M.count(s)), G, K.Sh.nil{}], False{}, (Kn.wk.fs(s), (L.le.refl(G), (Unit{}, Unit{}))), w)

# a stuck value is no pair
def prj.walk(h: Nv.Out, q: Bk.Quan, -k: List<&2, Word(8n)>, -pr: List<&2, Nv.Pend>, +kd: List<&2, Cd.Def>, +xr: List<&2, El.Arg>, +x: Bk.Term, w: Bl(h, kd, Pl(xr), K.Sh.nil{})) -> RunK(Nv.Prj.out(Some{k}, Con{Nv.Pend.arg{True{}}, pr}, h), kd, Con{El.Arg{q, x}, xr}):
  match h q:
    case Nv.Out{_, _, _, _, _} Bk.Quan.Q0{}:
      ({==}, Unit{})
    case Nv.Out{+s, +c, _, _, _} Bk.Quan.Q1{}:
      ({==}, stuck.pair(s, c, kd, xr, w))
    case Nv.Out{+s, +c, _, _, _} Bk.Quan.Q2{}:
      ({==}, stuck.pair(s, c, kd, xr, w))

# The walk
# --------

# THEOREM: the code of the term t in the walk, with the arguments xs, when the walk does not
# need one more
def walk.k(+ds: List<&2, Bk.Def>, t: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +hd: Maybe<&2, Bool>, nw: {El.Eval.waits(El.Eval.walk(t, e, xs)) == False{} : Bool}, +hr: AllRaw(tn), hh: HdOk(hd, t)) ->
  RunK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, Some{k}, hd, Pn(xs)), Nv.Book.code(ds), xs):
  match t xs:
    case Bk.Term.Lam{_, _} Nil{}:
      B.ft(RunK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, Some{k}, hd, xs), Nv.Book.code(ds), xs), nw)
    case Bk.Term.Lam{+p, +b} Con{El.Arg{+q, +x}, +xr}:
      +sg = Nv.Sigs.of(ds)
      %Equal.sym(Bool, Nv.Lam.is_raw(Cd.Quan.is_dead(p), Con{Nv.Pend.arg{True{}}, Pn(xr)}), True{}, By.bool(Cd.Quan.is_dead(p), dead => {Nv.Lam.is_raw(dead, Con{Nv.Pend.arg{True{}}, Pn(xr)}) == True{} : Bool}, {==}, {==})) :
        RunK(Nv.Lam.out(Some{k}, Con{Nv.Pend.arg{True{}}, Pn(xr)}, p, Nv.Term.out(sg, b, Con{_, tn}, Some{k}, None{}, Pn(xr))), Nv.Book.code(ds), xs)
      {\{Nv.Out: +s => +c => _ => _ => _ => \{Bk.Quan.Q0: \{Bk.Quan.Q0: ih2 => ({==}, bind.known(s, Pn(xr), k, c, Nv.Book.code(ds), xr, Pl(Con{El.Arg{Bk.Quan.Q0{}, x}, xr}), K.Sh.lab{Cd.Name.quan(True{})}, fits.kd(c, Nv.Book.code(ds), [Kn.Fs(M.count(s)), Pl(xr), K.Sh.nil{}], ih2({==})))); \{Bk.Quan.Q1: ih2 => ({==}, Unit{}); \{Bk.Quan.Q2: ih2 => ({==}, Unit{}); \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: ih2 => ({==}, Unit{}); \{Bk.Quan.Q1: ih2 => ({==}, bind.known(s, Pn(xr), k, c, Nv.Book.code(ds), xr, Pl(Con{El.Arg{Bk.Quan.Q1{}, x}, xr}), K.Sh.lab{Cd.Name.quan(False{})}, fits.kd(c, Nv.Book.code(ds), [Kn.Fs(M.count(s)), Pl(xr), K.Sh.nil{}], ih2({==})))); \{Bk.Quan.Q2: ih2 => ({==}, bind.known(s, Pn(xr), k, c, Nv.Book.code(ds), xr, Pl(Con{El.Arg{Bk.Quan.Q2{}, x}, xr}), K.Sh.lab{Cd.Name.quan(False{})}, fits.kd(c, Nv.Book.code(ds), [Kn.Fs(M.count(s)), Pl(xr), K.Sh.nil{}], ih2({==})))); \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: ih2 => ({==}, Unit{}); \{Bk.Quan.Q1: ih2 => ({==}, Unit{}); \{Bk.Quan.Q2: ih2 => ({==}, Unit{}); \{}}}}; \{}}}}; \{}} : @b2: Nv.Out -> @+p2: Bk.Quan -> @+q2: Bk.Quan -> @ih2: (@i2: {El.Quan.binds(p2, q2, x) == True{} : Bool} -> RunK(b2, Nv.Book.code(ds), xr)) -> RunK(Nv.Lam.out(Some{k}, Con{Nv.Pend.arg{True{}}, Pn(xr)}, p2, b2), Nv.Book.code(ds), Con{El.Arg{q2, x}, xr})}(Nv.Term.out(sg, b, Con{True{}, tn}, Some{k}, None{}, Pn(xr)), p, q, i => walk.k(ds, b, Con{x, e}, xr, Con{True{}, tn}, k, None{}, (%i : {El.Eval.waits(El.Eval.walk.if(_, El.Eval.walk(b, Con{x, e}, xr))) == False{} : Bool}; nw), hr, Unit{}))
    case Bk.Term.Prj{_} Nil{}:
      B.ft(RunK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, Some{k}, hd, xs), Nv.Book.code(ds), xs), nw)
    case Bk.Term.Prj{+h} Con{El.Arg{+q, +x}, +xr}:
      +sg = Nv.Sigs.of(ds)
      prj.walk(Nv.Term.out(sg, h, tn, Some{k}, None{}, Con{Nv.Pend.two{True{}}, Pn(xr)}), q, k, Pn(xr), Nv.Book.code(ds), xr, x, pair.bl(sg, h, tn, k, None{}, True{}, Pn(xr), Nv.Book.code(ds), Pl(xr), K.Sh.nil{}))
    case Bk.Term.Mat{_, _, _} Nil{}:
      B.ft(RunK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, Some{k}, hd, xs), Nv.Book.code(ds), xs), nw)
    case Bk.Term.Mat{+j, +h, +m} Con{El.Arg{+q, +x}, +xr}:
      +sg = Nv.Sigs.of(ds)
      +ps = {Con{Nv.Pend.arg{True{}}, Pn(xr)} : List<&2, Nv.Pend>}
      {\{Nv.Out: _ => _ => _ => _ => _ => \{Nv.Out: _ => _ => _ => _ => _ => \{Bk.Quan.Q0: ({==}, Unit{}); \{Bk.Quan.Q1: ({==}, Unit{}); \{Bk.Quan.Q2: ({==}, Unit{}); \{}}}}; \{}}; \{}} : @h3: Nv.Out -> @m2: Nv.Out -> @q3: Bk.Quan -> RunK(Nv.Mat.out(Some{k}, Con{Nv.Pend.arg{True{}}, Pn(xr)}, Nv.Mode.one{}, j, h3, m2), Nv.Book.code(ds), Con{El.Arg{q3, x}, xr})}(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(Nv.Mode.one{}, ps)), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(Nv.Mode.one{}, ps)), q)
    case Bk.Term.Efq{} Nil{}:
      B.ft(RunK(Nv.Term.out(Nv.Sigs.of(ds), t, tn, Some{k}, hd, xs), Nv.Book.code(ds), xs), nw)
    case Bk.Term.Efq{} Con{_, _}:
      ({==}, Unit{})
    case Bk.Term.App{+q, +f, +x} +xs0:
      +tk = Nv.Head.takes(hd, f)
      +et = {By.maybe(Bool, hd, hd2 => @h2: HdOk(hd2, Bk.Term.App{q, f, x}) -> {Nv.Head.takes(hd2, f) == El.Term.takes(El.Term.head(f)) : Bool}, h2 => {==}, _ => h2 => h2)(hh) : {tk == El.Term.takes(El.Term.head(f)) : Bool}}
      {\{Mk.CV.run: +er => _ => (+sg2 = Nv.Sigs.of(ds); +ox = Nv.Term.out(sg2, x, tn, None{}, None{}, Nil{}); %Equal.sym(Nv.Call, Nv.Call.mode(tk, True{}, x, tn), Nv.Call.run{}, er) : RunK(Nv.App.out(Some{k}, _, Cd.Quan.is_dead(q), Pn(xs0), Nv.Term.out(sg2, f, tn, Nv.Call.in_tree(_, Some{k}), Some{tk}, Nv.Call.args(_, Pn(xs0))), ox), Nv.Book.code(ds), xs0); run.known(Nv.Term.out(sg2, f, tn, None{}, Some{tk}, Nil{}), ox, Cd.Quan.is_dead(q), k, Nv.Book.code(ds), xs0, T.out.k(ds, f, tn, None{}, Some{tk}, Nil{}, Unit{}, Unit{}), T.out.k(ds, x, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))); \{Mk.CV.arg: +v2 => +t2 => +ex => +ek => +eg => _ => +e2 => (+sg2 = Nv.Sigs.of(ds); +ox = Nv.Term.out(sg2, x, tn, None{}, None{}, Nil{}); %Equal.sym(Nv.Call, Nv.Call.mode(tk, True{}, x, tn), Mk.cva(v2, t2), e2) : RunK(Nv.App.out(Some{k}, _, Cd.Quan.is_dead(q), Pn(xs0), Nv.Term.out(sg2, f, tn, Nv.Call.in_tree(_, Some{k}), Some{tk}, Nv.Call.args(_, Pn(xs0))), ox), Nv.Book.code(ds), xs0); arg.of(t2, v2, q, El.Env.sub(e, v2), sg2, f, tk, tn, ox, k, Nv.Book.code(ds), xs0, (%eg : Raw(_); get.raw(tn, v2, hr)), walk.k(ds, f, e, Con{El.Arg{q, El.Env.sub(e, v2)}, xs0}, tn, k, Some{tk}, (+u = El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v2}}, e, 0n)); %Equal.trans(Bool, El.Term.takes(El.Term.head(f)), tk, True{}, Equal.sym(Bool, tk, El.Term.takes(El.Term.head(f)), et), ek) : {El.Eval.waits(El.Eval.walk.app(_, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v2)}, xs0}), u)) == False{} : Bool}; %Equal.sym(Bk.Term, Bk.Term.Var{v2}, x, ex) : {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, _}, e, xs0)) == False{} : Bool}; nw), hr, et))); \{}}} : @w2: Mk.CV<tk, True{}, x, tn> -> RunK(Nv.App.out(Some{k}, Nv.Call.mode(tk, True{}, x, tn), Cd.Quan.is_dead(q), Pn(xs0), Nv.Term.out(Nv.Sigs.of(ds), f, tn, Nv.Call.in_tree(Nv.Call.mode(tk, True{}, x, tn), Some{k}), Some{tk}, Nv.Call.args(Nv.Call.mode(tk, True{}, x, tn), Pn(xs0))), Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{})), Nv.Book.code(ds), xs0)}(Mk.cv(tk, True{}, x, tn))
    case Bk.Term.Var{+i} +xs0:
      leaf.run(Nv.Var.out(i, List.get(&2, Bool, tn, i)), k, xs0, Nv.Book.code(ds), T.out.k(ds, Bk.Term.Var{i}, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Ref{+k2} +xs0:
      leaf.run(Nv.Ref.out(k2, Nm.Trie.get(Nv.Sig, k2, Nv.Sigs.of(ds))), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Ann{+x, +T} +xs0:
      leaf.run(Nv.Ann.out(Nv.Term.out(Nv.Sigs.of(ds), x, tn, None{}, None{}, Nil{})), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Let{+q, +v, +f} +xs0:
      leaf.run(Nv.Let.out(q, Nv.Term.out(Nv.Sigs.of(ds), v, tn, None{}, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), k, xs0, Nv.Book.code(ds), T.out.k(ds, Bk.Term.Let{q, v, f}, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Typ{+q} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Min{+a, +b} +xs0:
      leaf.run(Nv.Min.out(Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.All{+q, +A, +B} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Sig{+q, +A, +B} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Tup{+q, +a, +b} +xs0:
      leaf.run(Nv.Tup.out(q, Nv.Term.out(Nv.Sigs.of(ds), a, tn, None{}, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), b, tn, None{}, None{}, Nil{})), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Enu{+ks} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Lab{+k2} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k2}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Eql{+a, +b, +T} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Rfl{} +xs0:
      leaf.run(Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
    case Bk.Term.Rwt{+j, +P, +f} +xs0:
      leaf.run(Nv.Rwt.out(Nv.Term.out(Nv.Sigs.of(ds), j, tn, None{}, None{}, Nil{}), Nv.Term.out(Nv.Sigs.of(ds), f, tn, None{}, None{}, Nil{})), k, xs0, Nv.Book.code(ds), T.out.k(ds, t, tn, None{}, None{}, Nil{}, Unit{}, Unit{}))
