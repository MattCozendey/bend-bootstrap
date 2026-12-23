# Kinds: the codes of a term
# ==========================

import Base
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./ops.bend as O
import ./codes.bend as C

# The code of a term and its raw code give a term, from the sorts X. The code of a
# spine's arguments gives a list, from an environment list.
def OutK(o: Nv.Out, +kd: List<&2, Cd.Def>, +X: List<&2, K.Sort>) -> Data:
  match o:
    case Nv.Out{_, c, r, a, _}:
      K.P3(K.Kd(c, kd, X, K.Sort.term{}), K.Kd(r, kd, X, K.Sort.term{}), K.Kd(a, kd, C.E1(), K.Sort.list{}))

# Values, and codes that run
# --------------------------

def value.k(-s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, -X: List<&2, K.Sort>, +k: K.Kd(c, kd, X, K.Sort.term{})) -> OutK(Nv.Out.value(s, c), kd, X):
  (k, k, Unit{})

def run.k(-s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, +k: K.Kd(c, kd, C.E1(), K.Sort.term{})) -> OutK(Nv.Out.run(s, c), kd, C.E1()):
  (k, (k, {==}), Unit{})

def call.k(-s: List<&2, Bool>, -c: Cd.Code, -a: Cd.Code, -p: Nv.Spine, -kd: List<&2, Cd.Def>, +k: K.Kd(c, kd, C.E1(), K.Sort.term{}), ka: K.Kd(a, kd, C.E1(), K.Sort.list{})) ->
  OutK(Nv.Out.call(s, c, a, p), kd, C.E1()):
  (k, (k, {==}), ka)

# Terms that take no argument apart
# ---------------------------------

def leaf.of(o: Nv.Ops, +t: Bool, +c: Cd.Code, +kd: List<&2, Cd.Def>, h: O.Tr(kd, C.E3(), C.E3(), o, K.Sort.list{}), k: K.Kd(c, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Pend.leaf.of(o, t, c), kd, C.E3(), K.Sort.term{}):
  match o:
    case Nv.Ops{+ops, +p, n}:
      (+X, he, hx, ha, _) = h
      +c2 = {Cd.Code.cut{[Nv.Atom.e()], c} : Cd.Code}
      +f = {Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
      O.ex.kd(ops, kd, C.E3(), X, Cd.Code.push{f, [p], c2}, K.Sort.term{}, he,
        C.one.at(p, kd, X, K.Sort.list{}, vs => Sigma<&2, &2, K.Sort, j => K.P2(K.Kd(c2, kd, X, j), K.Kd(f, kd, K.Sorts.snoc(vs, j), K.Sort.term{}))>, ha,
          (K.Sort.term{},
            C.one.at(Nv.Atom.e(), kd, X, K.Sort.list{}, {vs => K.Kd(c, kd, vs, K.Sort.term{}) : List<&2, K.Sort> -> Data}, O.as.ext(Nv.Atom.e(), kd, C.E3(), X, K.Sort.list{}, hx, {==}), k),
            ({==}, {==}, {==}))))

def leaf.kd(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +c: Cd.Code, +kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.E1(), K.Sort.term{})) ->
  K.Kd(Nv.Pend.leaf(ps, me, c), kd, C.Env(ps, me), K.Sort.term{}):
  match ps me:
    case Nil{} None{}:
      k
    case Nil{} Some{_}:
      k
    case Con{+d, +rest} _:
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, kd,
        O.tr.args(Con{d, rest}, kd, Nv.Atom.p(), 3n, Nil{}, C.E3(), C.E3(), {==}, {==}, {==}), k)

def leaf.with(+ps: List<&2, Nv.Pend>, +me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out, +kd: List<&2, Cd.Def>, h: OutK(o, kd, C.E1())) -> OutK(Nv.Out.leaf.with(ps, me, o), kd, C.Env(ps, me)):
  match o:
    case Nv.Out{s, +c, _, _, _}:
      (k, _, _) = h
      value.k(s, Nv.Pend.leaf(ps, me, c), kd, C.Env(ps, me), leaf.kd(ps, me, c, kd, k))

def leaf.k(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Nv.Out, +kd: List<&2, Cd.Def>, h: OutK(o, kd, C.E1())) -> OutK(Nv.Out.leaf(ps, me, o), kd, C.Env(ps, me)):
  match ps me:
    case Nil{} None{}:
      h
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, kd, h)
    case Con{+d, +rest} +m:
      leaf.with(Con{d, rest}, m, o, kd, h)

# Terms that take an argument
# ---------------------------

def fun.code(dead: Bool, -c: Cd.Code, -kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.E3(), K.Sort.term{})) -> K.Kd(Nv.Fun.code(dead, c), kd, [K.Sort.list{}, K.Sort.term{}], K.Sort.term{}):
  ({==}, {==}, {==}, {==}, k)

def fun.k(ps: List<&2, Nv.Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +dead: Bool, -s: List<&2, Bool>, -c: Cd.Code, -kd: List<&2, Cd.Def>, k: K.Kd(c, kd, C.E3(), K.Sort.term{})) ->
  OutK(Nv.Fun.out(ps, me, dead, s, c), kd, C.Env(ps, me)):
  match ps me:
    case Nil{} None{}:
      value.k(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, kd, C.E1(), (fun.code(dead, c, kd, k), {==}))
    case Nil{} Some{n}:
      value.k(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{n, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, kd, C.E3(), ({==}, k, {==}, {==}))
    case Con{_, _} _:
      value.k(s, c, kd, C.E3(), k)
