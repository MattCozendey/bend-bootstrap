# Kinds: App
# ==========

import Base
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./ops.bend as O
import ./codes.bend as C
import ./outs.bend as Ou

# A variable that is an argument
# ------------------------------

# x: the variable's value, in front of the pending list that o makes
def arg.enter(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +x: Cd.Atom, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +X1: List<&2, K.Sort>,
  t: O.Tr(kd, C.E3(), X1, o, K.Sort.list{}), +hx: K.As(x, kd, X1, K.Sort.term{}), +hy: O.Ext(C.E3(), X1), k: K.Kd(c, kd, C.Env(ps, me), K.Sort.term{})) ->
  K.Kd(Nv.Call.arg.enter(me, o, dead, s, v, x, ps, c), kd, C.E3(), K.Sort.term{}):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      (+X, he, +hz, ha, +hn) = t
      +L = {K.Sort.list{} : K.Sort}
      +Y1 = K.Sorts.snoc(X, L)
      +n1 = O.len.snoc2(X, L, n, hn)
      +Y2 = K.Sorts.snoc(Y1, L)
      +c2 = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ps, Cd.Atom.loc{1n+n}, c)
      +e0 = O.as.ext(Nv.Atom.e(), kd, X1, X, L, hz, O.as.ext(Nv.Atom.e(), kd, C.E3(), X1, L, hy, {==}))
      +z0 = O.as.ext(Nv.Atom.all(), kd, X1, X, L, hz, O.as.ext(Nv.Atom.all(), kd, C.E3(), X1, L, hy, {==}))
      O.ex.kd(ops, kd, C.E3(), X, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, c2}}, K.Sort.term{}, he,
        (O.as.ext(x, kd, X1, X, K.Sort.term{}, hz, hx), ha, {==}, O.at.new2(X, L, n, hn),
          C.trim.kd(ps, me, s, v, Nv.Atom.e(), 2n+n, Cd.Atom.loc{1n+n}, c, kd, Y2, K.Sort.term{}, O.as.snocs([L, L], Nv.Atom.e(), kd, X, L, e0), O.len.snoc2(Y1, L, 1n+n, n1),
            C.pv.of(ps, me, kd, Y2, Cd.Atom.loc{1n+n}, O.at.new2(Y1, L, 1n+n, n1), O.as.snocs([L, L], Nv.Atom.all(), kd, X, L, z0)), k)))

def arg.found(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>,
  h: O.Tr(kd, C.E3(), C.E3(), o, K.Sort.term{}), k: K.Kd(c, kd, C.E3(), K.Sort.term{})) -> K.Kd(Nv.Call.arg.found(me, o, dead, s, v, t, ps, c), kd, C.E3(), K.Sort.term{}):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      (+X, he, +hz, ha, hn) = h
      arg.enter(me, Nv.Pend.args.ops(ps, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ps)}, c, kd, X,
        O.tr.args(ps, kd, Nv.Atom.p(), n, ops, C.E3(), X, he, hn, O.as.ext(Nv.Atom.p(), kd, C.E3(), X, K.Sort.list{}, hz, {==})), ha, hz, k)

def arg.code(+me: Maybe<&2, List<&2, Word(8n)>>, v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ps: List<&2, Nv.Pend>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.E3(), K.Sort.term{})) ->
  K.Kd(Nv.Call.arg.code(me, v, dead, s, t, ps, c), kd, C.E3(), K.Sort.term{}):
  match v:
    case Some{+i}:
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ps, c, kd,
        O.tr.entry(Nv.Mask.rank(s, i), kd, Nv.Atom.e(), 3n, Nil{}, C.E3(), C.E3(), {==}, {==}, {==}), k)
    case None{}:
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ps, c, kd, (C.E3(), {==}, O.ext.refl(C.E3()), {==}, {==}), k)

def arg.out(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, -s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.E3(), K.Sort.term{})) ->
  Ou.OutK(Nv.Call.arg.out(ps, me, s, c), kd, C.Env(ps, me)):
  match ps me:
    case Nil{} None{}:
      Ou.run.k(s, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c}, kd, k)
    case Nil{} Some{_}:
      Ou.value.k(s, c, kd, C.E3(), k)
    case Con{_, _} _:
      Ou.value.k(s, c, kd, C.E3(), k)

# Calls of a def
# --------------

def spine.call(ds: List<&2, Bool>, +l: Cd.Atom, +n: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>,
  hl: K.As(l, kd, X, K.Sort.list{}), +hn: {O.len(X) == n : Nat}, ha: K.Terms(as, kd, X)) -> K.Kd(Nv.Spine.call(ds, l, n, k, as), kd, X, K.Sort.term{}):
  match ds:
    case Nil{}:
      (ha, {==})
    case Con{+d, rest}:
      (hl, spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, kd, O.Xo(X), O.open.tail(kd, X, n, hn), O.open.n(X, n, hn),
        ({==}, O.open.head(kd, X, n, hn), O.terms.open(as, kd, X, ha))))

# the arguments are a list
def spine.args(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>, ka: K.Kd(a, kd, C.E1(), K.Sort.list{}), kx: K.Kd(x, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Spine.args(ds, sf, a, sx, x), kd, C.E1(), K.Sort.list{}):
  match ds:
    case Nil{}:
      (K.Sort.term{}, kx, ({==}, {==}, {==}))
    case Con{_, _}:
      C.wait.kd(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, kd, K.Sort.list{}, K.Sort.list{}, (K.Sort.term{}, kx, ({==}, {==}, {==})), ka)

def spine.run(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +a: Cd.Code, +x: Cd.Code, +kd: List<&2, Cd.Def>, ka: K.Kd(a, kd, C.E1(), K.Sort.list{}), kx: K.Kd(x, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Spine.run(ds, k, d, a, x), kd, C.E1(), K.Sort.term{}):
  match ds:
    case Nil{}:
      (K.Sort.term{}, kx, (({==}, {==}, Unit{}), {==}))
    case Con{+e, +rest}:
      (K.Sort.list{}, ka, spine.call(Con{d, Con{e, rest}}, Nv.Atom.e(), 1n, k, Nil{}, kd, C.E1(), {==}, {==}, Unit{}))

def call.run(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd.Code, +af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +kd: List<&2, Cd.Def>,
  kf: K.Kd(cf, kd, C.E1(), K.Sort.term{}), ka: K.Kd(af, kd, C.E1(), K.Sort.list{}), +kx: K.Kd(x, kd, C.E1(), K.Sort.term{})) -> Ou.OutK(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), kd, C.E1()):
  match p:
    case Nv.Spine.of{+k, +ds, 1n+r}:
      +a = Nv.Spine.args(ds, sf, af, sx, x)
      +kz = spine.args(ds, sf, af, sx, x, kd, ka, kx)
      Ou.call.k(Nv.Mask.or(sf, sx), Nv.Spine.run(ds, k, dead, a, x), a, Nv.Spine.of{k, Con{dead, ds}, r}, kd, spine.run(ds, k, dead, a, x, kd, kz, kx), kz)
    case Nv.Spine.of{_, _, 0n}:
      +f = Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x)
      Ou.run.k(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, f, cf), kd, C.wait.kd(sx, sf, f, cf, kd, K.Sort.term{}, K.Sort.term{}, (K.Sort.term{}, kx, ({==}, {==}, {==})), kf))
    case Nv.Spine.none{}:
      +f = Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x)
      Ou.run.k(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, f, cf), kd, C.wait.kd(sx, sf, f, cf, kd, K.Sort.term{}, K.Sort.term{}, (K.Sort.term{}, kx, ({==}, {==}, {==})), kf))

def pick.k(raw: Bool, -c: Cd.Code, -r: Cd.Code, -kd: List<&2, Cd.Def>, kc: K.Kd(c, kd, C.E1(), K.Sort.term{}), kr: K.Kd(r, kd, C.E1(), K.Sort.term{})) -> K.Kd(Nv.Code.pick(raw, c, r), kd, C.E1(), K.Sort.term{}):
  match raw:
    case True{}:
      kr
    case False{}:
      kc

def app.k(+me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Call, +dead: Bool, +ps: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, +kd: List<&2, Cd.Def>,
  hf: Ou.OutK(f, kd, C.Env(Nv.Call.args(o, ps), Nv.Call.in_tree(o, me))), hx: Ou.OutK(x, kd, C.E1())) -> Ou.OutK(Nv.App.out(me, o, dead, ps, f, x), kd, C.Env(ps, me)):
  match o:
    case Nv.Call.arg{+v, +t}:
      match f:
        case Nv.Out{+s, +c, _, _, _}:
          (kc, _, _) = hf
          arg.out(ps, me, Nv.Call.arg.needs(v, s), Nv.Call.arg.code(me, v, dead, s, t, ps, c), kd, arg.code(me, v, dead, s, t, ps, c, kd, kc))
    case Nv.Call.run{}:
      match f x:
        case Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
          (kf, _, ka) = hf
          (kc, kr, _) = hx
          Ou.leaf.k(ps, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx)), kd,
            call.run(dead, p, sf, cf, af, sx, Nv.Code.pick(dead, cx, rx), kd, kf, ka, pick.k(dead, cx, rx, kd, kc, kr)))
