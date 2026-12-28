# selection: the code of a block is valid
# =======================================
#
# By the structure of the block's code, for any environment whose words are valid.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./array_call.bend as Ac
import ./find.bend as F
import ./found.bend as Fo
import ./valid.bend as V
import ./valid_env.bend as E
import ./valid_code.bend as C

# Codes with their room
# ---------------------

# the instructions of g, which has bound n locals
def Gen.ok(g: Sl.Gen, +n: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  match g:
    case Sl.Gen{c, _}:
      V.Ins.ok(c, n, fs)

def gen.with(g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -n2: Nat, -n: Nat, -fs: List<&2, Nt.Fun>, h: Gen.ok(g, n2, fs),
  step: @+c: Nt.Ins -> V.Ins.ok(c, n2, fs) -> V.Ins.ok(f(c), n, fs)) -> Gen.ok(Sl.Gen.with(g, m, f), n, fs):
  match g:
    case Sl.Gen{+c, _}:
      step(c, h)

def gen.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -n: Nat, -fs: List<&2, Nt.Fun>,
  a: Gen.ok(g, n, fs), b: Gen.ok(h, n, fs),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> V.Ins.ok(c, n, fs) -> V.Ins.ok(d, n, fs) -> V.Ins.ok(f(c, d), n, fs)) ->
  Gen.ok(Sl.Gen.or(g, h, f), n, fs):
  match g h:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      step(c, d, a, b)

# the two codes have bound m locals
def gen.or2(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -m: Nat, -n: Nat, -fs: List<&2, Nt.Fun>, a: Gen.ok(g, m, fs), b: Gen.ok(h, m, fs),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> V.Ins.ok(c, m, fs) -> V.Ins.ok(d, m, fs) -> V.Ins.ok(f(c, d), n, fs)) -> Gen.ok(Sl.Gen.or(g, h, f), n, fs):
  match g h:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      step(c, d, a, b)

def gen.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -n: Nat, -fs: List<&2, Nt.Fun>,
  a: Gen.ok(g, n, fs), b: Gen.ok(h, n, fs), e: Gen.ok(i, n, fs),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> @+u: Nt.Ins -> V.Ins.ok(c, n, fs) -> V.Ins.ok(d, n, fs) -> V.Ins.ok(u, n, fs) ->
    V.Ins.ok(f(c, d, u), n, fs)) -> Gen.ok(Sl.Gen.or3(g, h, i, f), n, fs):
  match g h i:
    case Sl.Gen{+c, _} Sl.Gen{+d, _} Sl.Gen{+u, _}:
      step(c, d, u, a, b, e)

# Arms
# ----

def fields.ok(r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n), +hc: V.Ins.ok(c, Nat.add(r, n), fs)) ->
  V.Ins.ok(Sl.Ins.fields(r, k, e, i, c), n, fs):
  match r:
    case 0n:
      hc
    case 1n+(+p):
      (he, fields.ok(p, k, e, 1n+i, c, 1n+n, fs, E.exp.more(e, n, 1n+n, E.le.up(1n, n), he), (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), K.add.succ(p, n)) : V.Ins.ok(c, _, fs); hc)))

# the word e in a local
def bind.gen(e: Nt.Exp, +n: Nat, go: Nat -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n),
  hgo: @+l: Nat -> @+n2: Nat -> V.T(Nat.is_lt(l, n2)) -> V.Le(n, n2) -> Gen.ok(go(l, n2), n2, fs)) -> Gen.ok(Sl.Exp.bind(e, n, go), n, fs):
  match e:
    case Nt.Exp.loc{+l}:
      hgo(l, n, he, K.le.refl(n))
    case Nt.Exp.imm{+w}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.imm{w}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.reg{+i}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.reg{i}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.load{+x, +i}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.field{+j, +x, +i}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.byte{+x, +b}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.op{+o, +x, +b}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))
    case Nt.Exp.if{+o, +x, +b, +u, +v}:
      gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, 1n+n, n, fs, hgo(n, 1n+n, E.lt.one(n), E.le.up(1n, n)), c => h => (he, h))

def half.ok(d: Bool, +l: Nat, +n: Nat, +h: V.T(Nat.is_lt(l, n))) -> V.Exp.ok(Sl.Exp.half(l, d), n):
  match d:
    case True{}:
      ({==}, (h, ({==}, (({==}, (h, {==})), h))))
    case False{}:
      ({==}, (h, ({==}, (({==}, (h, {==})), h))))

def tree.ok(+e: Nt.Exp, +n: Nat, +he: V.Exp.ok(e, n)) -> V.Exp.ok(Sl.Exp.tree(e), n):
  ({==}, (he, ({==}, (({==}, (({==}, (he, {==})), ({==}, ({==}, {==})))), he))))

def seen.ok(t: Sl.Tree, +e: Nt.Exp, +n: Nat, +he: V.Exp.ok(e, n)) -> V.Exp.ok(Sl.Exp.seen(t, e), n):
  match t:
    case Sl.Tree.none{}:
      he
    case Sl.Tree.leaf{}:
      tree.ok(e, n, he)
    case Sl.Tree.node{}:
      tree.ok(e, n, he)

# the environment and the next local of a case of a constructor
def arm.let(+r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)), n, fs):
  +env2 = Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env)
  +n2 = Nat.add(r, n)
  +l = E.le.up(r, n)
  gen.with(go(env2, n2), 0n, c => Sl.Ins.fields(r, k, e, 0n, c), n2, n, fs,
    hgo(env2, n2, E.env.with(Sl.Exp.locs(r, n, Nil{}), env, n2, E.exps.locs(r, n, n2, Nil{}, K.le.refl(n2), Unit{}), E.env.more(env, n, n2, l, hv)), l),
    c => h => fields.ok(r, k, e, 0n, c, n, fs, he, h))

def arm.none(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Arm.gen(s, Sl.Tree.none{}, r, k, e, n, env, go), n, fs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      hgo(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, E.env.with(Sl.Exp.loads(r, l, 0n), env, n, E.exps.loads(r, l, 0n, n, he), hv), K.le.refl(n))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      arm.let(r, k, Nt.Exp.imm{w}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      arm.let(r, k, Nt.Exp.reg{i}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.load{+a, +i}:
      arm.let(r, k, Nt.Exp.load{a, i}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.field{+j, +a, +i}:
      arm.let(r, k, Nt.Exp.field{j, a, i}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      arm.let(r, k, Nt.Exp.byte{a, b}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.op{+o, +a, +b}:
      arm.let(r, k, Nt.Exp.op{o, a, b}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.if{+o, +a, +b, +u, +v}:
      arm.let(r, k, Nt.Exp.if{o, a, b, u, v}, n, env, go, fs, he, hv, hgo)
    case Sl.Fields.let{} +e0:
      arm.let(r, k, e0, n, env, go, fs, he, hv, hgo)

# the value in the local 1 + n, after a word in the local n
def env.whole(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n):
  E.env.snoc(env, Nt.Exp.loc{1n+n}, 2n+n, E.env.more(env, n, 2n+n, E.le.up(2n, n), he), E.lt.one(1n+n))

def env.next(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n):
  E.env.snoc(env, Nt.Exp.loc{n}, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), he), E.lt.one(n))

def Leaf(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}

def Halves(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}

def node.with(g: Sl.Gen, +l: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +hl: V.T(Nat.is_lt(l, n)), h: Gen.ok(g, 2n+n, fs)) -> Gen.ok(Sl.Gen.with(g, 0n, Halves(l)), n, fs):
  match g:
    case Sl.Gen{+c, _}:
      (half.ok(True{}, l, n, hl), (half.ok(False{}, l, 1n+n, E.exp.more(Nt.Exp.loc{l}, n, 1n+n, E.le.up(1n, n), hl)), h))

def node.let(g: Sl.Gen, +e: Nt.Exp, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n), h: Gen.ok(g, 3n+n, fs)) -> Gen.ok(Sl.Gen.with(Sl.Gen.with(g, 0n, Halves(n)), 0n, c => Nt.Ins.let{e, c}), n, fs):
  match g:
    case Sl.Gen{+c, _}:
      (he, (half.ok(True{}, n, 1n+n, E.lt.one(n)), (half.ok(False{}, n, 2n+n, E.lt.two(n)), h)))

# the environment with two more locals
def env.both(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n):
  env.next(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, env.next(env, n, he))

def arm.node(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Arm.gen(s, Sl.Tree.node{}, r, k, e, n, env, go), n, fs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      node.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), l, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, env.both(env, n, hv), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.imm{w}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.reg{i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.load{+x, +i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.load{x, i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.field{+j, +x, +i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.field{j, x, i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.byte{+x, +b}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.byte{x, b}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.op{+o, +x, +b}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.op{o, x, b}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.load{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.if{o, x, b, u, v}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      node.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), l, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n, env.both(env, n, hv), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.imm{+w}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.imm{w}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.reg{+i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.reg{i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.load{+x, +i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.load{x, i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.field{+j, +x, +i}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.field{j, x, i}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.byte{+x, +b}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.byte{x, b}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.op{+o, +x, +b}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.op{o, x, b}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))
    case Sl.Fields.let{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      node.let(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), Nt.Exp.if{o, x, b, u, v}, n, fs, he, hgo(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n, env.both(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(3n, n)))

def leaf.with(g: Sl.Gen, +l: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +sees: V.T(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())), +hl: V.T(Nat.is_lt(l, n)), h: Gen.ok(g, 1n+n, fs)) -> Gen.ok(Sl.Gen.with(g, Sl.Row.most(), Leaf(l)), n, fs):
  match g:
    case Sl.Gen{+c, _}:
      ({==}, (hl, ({==}, (hl, ((hl, Unit{}), (sees, h))))))

def leaf.let(g: Sl.Gen, +e: Nt.Exp, +n: Nat, +fs: List<&2, Nt.Fun>, +sees: V.T(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())), +he: V.Exp.ok(e, n), h: Gen.ok(g, 2n+n, fs)) ->
  Gen.ok(Sl.Gen.with(Sl.Gen.with(g, Sl.Row.most(), Leaf(n)), 0n, c => Nt.Ins.let{e, c}), n, fs):
  match g:
    case Sl.Gen{+c, _}:
      +hl = E.lt.one(n)
      (he, ({==}, (hl, ({==}, (hl, ((hl, Unit{}), (sees, h)))))))

def arm.leaf(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>, +sees: V.T(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())),
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, k, e, n, env, go), n, fs):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      leaf.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), l, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, env.next(env, n, hv), E.le.up(1n, n)))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.imm{w}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.reg{i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.load{+x, +i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.load{x, i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.field{+j, +x, +i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.field{j, x, i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.byte{+x, +b}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.byte{x, b}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.op{+o, +x, +b}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.op{o, x, b}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.load{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.if{o, x, b, u, v}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      leaf.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), l, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n, env.next(env, n, hv), E.le.up(1n, n)))
    case Sl.Fields.let{} Nt.Exp.imm{+w}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.imm{w}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.reg{+i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.reg{i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.load{+x, +i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.load{x, i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.field{+j, +x, +i}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.field{j, x, i}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.byte{+x, +b}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.byte{x, b}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.op{+o, +x, +b}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.op{o, x, b}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))
    case Sl.Fields.let{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      leaf.let(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), Nt.Exp.if{o, x, b, u, v}, n, fs, sees, he, hgo(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n, env.next(env, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), hv)), E.le.up(2n, n)))

def arm.gen(s: Sl.Fields, t: Sl.Tree, +e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>, +sees: V.T(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())),
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Arm.gen(s, t, r, k, e, n, env, go), n, fs):
  match t:
    case Sl.Tree.none{}:
      arm.none(s, e, r, k, n, env, go, fs, he, hv, hgo)
    case Sl.Tree.leaf{}:
      arm.leaf(s, e, r, k, n, env, go, fs, sees, he, hv, hgo)
    case Sl.Tree.node{}:
      arm.node(s, e, r, k, n, env, go, fs, he, hv, hgo)

def arm.ins(only: Bool, +k: List<&2, Word(8n)>, +r: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n),
  a: V.Ins.ok(h, n, fs), b: V.Ins.ok(o, n, fs), c: V.Ins.ok(m, n, fs)) -> V.Ins.ok(Sl.Arm.ins(only, k, r, e, h, o, m), n, fs):
  match only:
    case True{}:
      ({==}, (he, ({==}, (a, c))))
    case False{}:
      ({==}, (he, ({==}, (({==}, (he, ({==}, (a, b)))), c))))

# The word of a tested atom
# -------------------------

def exp.local(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> V.Exp.ok(e2, n2) -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(e2, env2, n2), n2, fs)) ->
  Gen.ok(Sl.Exp.local(e, i, env, n, go), n, fs):
  match e:
    case Nt.Exp.load{+x, +j}:
      +env2 = Sl.Env.set(env, i, Nt.Exp.loc{n})
      +l = E.le.up(1n, n)
      gen.with(go(Nt.Exp.loc{n}, env2, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c}, 1n+n, n, fs,
        hgo(Nt.Exp.loc{n}, env2, 1n+n, E.lt.one(n), E.env.set(env, i, Nt.Exp.loc{n}, 1n+n, E.env.more(env, n, 1n+n, l, hv), E.lt.one(n)), l), c => h => (he, h))
    case Nt.Exp.loc{+l}:
      hgo(Nt.Exp.loc{l}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.imm{+w}:
      hgo(Nt.Exp.imm{w}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.reg{+j}:
      hgo(Nt.Exp.reg{j}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.field{+k, +x, +j}:
      hgo(Nt.Exp.field{k, x, j}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.byte{+a, +b}:
      hgo(Nt.Exp.byte{a, b}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.op{+o, +a, +b}:
      hgo(Nt.Exp.op{o, a, b}, env, n, he, hv, K.le.refl(n))
    case Nt.Exp.if{+o, +a, +b, +u, +v}:
      hgo(Nt.Exp.if{o, a, b, u, v}, env, n, he, hv, K.le.refl(n))

def atom.local(a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  h: V.T(Fl.Atom.fits(a)), +hv: E.Env.ok(env, n),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> V.Exp.ok(e2, n2) -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(e2, env2, n2), n2, fs)) ->
  Gen.ok(Sl.Atom.local(a, env, n, go), n, fs):
  match a:
    case Fl.Atom.loc{+i}:
      exp.local(Sl.Env.at(env, i), i, env, n, go, fs, E.env.at(env, i, n, hv), hv, hgo)
    case Fl.Atom.imm{+v}:
      hgo(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, E.wd.of(v, h), hv, K.le.refl(n))

# Environments that grow
# ----------------------

# one more value, in the next local
def exp.next(+k: Nt.Exp, +n: Nat, h: V.Exp.ok(k, n)) -> V.Exp.ok(k, 1n+n):
  E.exp.more(k, n, 1n+n, E.le.up(1n, n), h)

def exp.next2(+k: Nt.Exp, +n: Nat, h: V.Exp.ok(k, n)) -> V.Exp.ok(k, 2n+n):
  E.exp.more(k, n, 2n+n, E.le.up(2n, n), h)

# two more, in the next two locals
def env.two(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), 2n+n):
  E.env.with(Sl.Exp.locs(2n, n, Nil{}), env, 2n+n, (E.lt.two(n), (E.lt.one(1n+n), Unit{})), E.env.more(env, n, 2n+n, E.le.up(2n, n), he))

# the two words of the pair in the next local
def env.pair(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), 1n+n):
  E.env.with(Sl.Exp.loads(2n, n, 0n), env, 1n+n, (E.lt.one(n), (E.lt.one(n), Unit{})), E.env.more(env, n, 1n+n, E.le.up(1n, n), he))

# the same, and its quantity first
def env.quan(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), 2n+n):
  E.env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env, 2n+n, (E.lt.one(1n+n), (E.lt.two(n), (E.lt.two(n), Unit{}))), E.env.more(env, n, 2n+n, E.le.up(2n, n), he))

# Parts of the tests
# ------------------

def fst(a: Bool, -b: Bool, h: V.T(Bool.and(a, b))) -> V.T(a):
  K.and.l(a, b, h)

def snd(a: Bool, -b: Bool, h: V.T(Bool.and(a, b))) -> V.T(b):
  K.and.r(a, b, h)

# the words of a jump, with the frame
def then.length(as: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp) -> {List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, as, [k])) == 1n+List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, rest, [k])), 1n+List.length(&2, Fl.Atom, rest), then.length(rest, env, k))

def jump.ok(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, named: F.Named(st, ps),
  fits: V.T(Fl.Atoms.fit(as)), jumps: V.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), List.length(&2, Fl.Atom, as))), he: E.Env.ok(env, n), hk: V.Exp.ok(k, n)) ->
  V.Ins.ok(Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, n, fs):
  (E.exps.append(Sl.Atom.exps(env, as), [k], n, E.atoms.ok(as, env, n, fits, he), (hk, Unit{})),
    (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, as, [k])), 1n+List.length(&2, Fl.Atom, as), then.length(as, env, k)) : V.T(Nt.Fun.is_in(fs, f, _));
     C.is_in(y, st, ps, fs, fe, f, 1n+List.length(&2, Fl.Atom, as), Fo.jump.in(y, st, ps, named, f, List.length(&2, Fl.Atom, as), jumps))))

def apply.in(t: Bool, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}) -> V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.apply(t)}, 3n)):
  match t:
    case True{}:
      C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n, {==})
    case False{}:
      C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n, {==})

# Codes
# -----

def code.gen(c: Fl.Code, +left: Nat, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Code.fits(c, left)), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))), +he: E.Env.ok(env, n), +hk: V.Exp.ok(k, n)) ->
  Gen.ok(Sl.Code.gen(c, env, k, n), n, fs):
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      +m = Nat.sub(left, 2n)
      +t = Fl.Op.fits(Fl.Op.whole{x}) && Nat.is_le(2n, left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, x), n, i), 2n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.whole(env, n, he), exp.next2(k, n, hk)),
        i => h => C.whole.ok(x, env, i, n, fs, fst(Fl.Op.fits(Fl.Op.whole{x}), Nat.is_le(2n, left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}))
      +t = Fl.Op.fits(Fl.Op.tup{q_o, a_o, b_o}) && Nat.is_le(Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.tup{q_o, a_o, b_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.tup{q_o, a_o, b_o}), Nat.is_le(Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.con{a_o, b_o}))
      +t = Fl.Op.fits(Fl.Op.con{a_o, b_o}) && Nat.is_le(Fl.Op.room(Fl.Op.con{a_o, b_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), i => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.con{a_o, b_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.con{a_o, b_o}), Nat.is_le(Fl.Op.room(Fl.Op.con{a_o, b_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.ctor{k_o, as_o}))
      +t = Fl.Op.fits(Fl.Op.ctor{k_o, as_o}) && Nat.is_le(Fl.Op.room(Fl.Op.ctor{k_o, as_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), i => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.ctor{k_o, as_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.ctor{k_o, as_o}), Nat.is_le(Fl.Op.room(Fl.Op.ctor{k_o, as_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.fun{f_o, as_o}))
      +t = Fl.Op.fits(Fl.Op.fun{f_o, as_o}) && Nat.is_le(Fl.Op.room(Fl.Op.fun{f_o, as_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), i => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.fun{f_o, as_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.fun{f_o, as_o}), Nat.is_le(Fl.Op.room(Fl.Op.fun{f_o, as_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.exp{f_o, as_o}))
      +t = Fl.Op.fits(Fl.Op.exp{f_o, as_o}) && Nat.is_le(Fl.Op.room(Fl.Op.exp{f_o, as_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), i => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.exp{f_o, as_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.exp{f_o, as_o}), Nat.is_le(Fl.Op.room(Fl.Op.exp{f_o, as_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}))
      +t = Fl.Op.fits(Fl.Op.prim{p_o, a_o, b_o}) && Nat.is_le(Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.prim{p_o, a_o, b_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.prim{p_o, a_o, b_o}), Nat.is_le(Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      +m = Nat.sub(left, Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}))
      +t = Fl.Op.fits(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}) && Nat.is_le(Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), i => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, i, n, y, st, ps, fs, fe, fst(Fl.Op.fits(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), Nat.is_le(Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.push{+f, +as, +d}:
      +m = Nat.sub(left, Fl.Frame.room(as))
      +t = Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left)
      gen.with(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)),
        i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, 1n+n, n, fs,
        code.gen(d, m, env, Nt.Exp.loc{n}, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, E.env.more(env, n, 1n+n, E.le.up(1n, n), he), E.lt.one(n)),
        i => h => C.push.ok(as, env, k, f, i, n, fs, fst(Fl.Atoms.hold(as, 2n), Nat.is_le(Fl.Frame.room(as), left), fst(t, Fl.Code.fits(d, m), fits)), he, hk, h))
    case Fl.Code.open{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, 2n+n, n, fs,
        code.gen(d, left, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, env.two(env, n, he), exp.next2(k, n, hk)),
        i => h => ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.head(), 1n, {==}), ((exp.next(e, n, ha), Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.tail(), 1n, {==}), h)))))
    case Fl.Code.split{+q, +a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(),
        i => Sl.Ins.pair(e, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.split(), 1n, {==}), (C.first.ok(q), (E.lt.one(n), ({==}, (h, {==})))))))))))
    case Fl.Code.unpair{+a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(),
        i => Sl.Ins.pair(e, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}), 2n+n, n, fs,
        code.gen(d, m, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.quan(env, n, he), exp.next2(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.split(), 1n, {==}), (({==}, (E.lt.one(n), ({==}, ({==}, {==})))), h))))))))
    case Fl.Code.pair{+q, +a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), 0n,
        i => Nt.Ins.let{e, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}}, 1n+n, n, fs,
        code.gen(d, left, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), (C.first.ok(q), (E.lt.one(n), ({==}, (h, {==}))))))
    case Fl.Code.data{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.data{}, e, Sl.Exp.any(), i, Sl.Ins.stuck()}, n, n, fs,
        code.gen(d, left, env, k, n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.rfl{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.rfl{}, e, Sl.Exp.any(), i, Sl.Ins.stuck()}, n, n, fs,
        code.gen(d, left, env, k, n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.mat{+a, +j, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = fst(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h, ({==}, (ha, ({==}, (h2, {==})))))))))
    case Fl.Code.norm{+a, +d}:
      +m = Nat.sub(left, Fl.Norm.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), i => Sl.Ins.norm(e, i), 1n+n, n, fs,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.norm(), 1n, {==}), h)))))))
    case Fl.Code.arm{+a, +j, +r, +u, +o, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +w = Fl.Arm.room(j, r)
      +left1 = Nat.sub(left, w)
      +t0 = Fl.Atom.fits(a) && Nat.is_le(w, left)
      +t1 = t0 && Fl.Code.fits(u, left1)
      +t2 = t1 && Fl.Code.fits(o, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(o, left), g2)
      +j1 = Fs.Code.jumps(u, bs) && Fs.Code.jumps(o, bs)
      +i1 = fst(j1, Fs.Code.jumps(v, bs), jumps)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(w, left), fst(t0, Fl.Code.fits(u, left1), g1)), he)
      gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, e, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(v, env, k, n),
        ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, v, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), e), ch, co, cm), n, fs,
        arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), e, r, j, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2), fs, C.call(y, st, ps, fs, fe, Sl.Rt.leaf(), 1n, {==}), ha, he,
          +env2 => +n2 => h => l => code.gen(u, left1, env2, k, n2, y, st, ps, fs, fe, named, snd(t0, Fl.Code.fits(u, left1), g1), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1),
            h, E.exp.more(k, n, n2, l, hk))),
        code.gen(o, left, env, k, n, y, st, ps, fs, fe, named, snd(t1, Fl.Code.fits(o, left), g2), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, left), fits), snd(j1, Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => co => cm => h1 => h2 => h3 => arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, v, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), e), ch, co, cm, n, fs, seen.ok(Sl.Tree.named(j), e, n, ha), h1, h2, h3))
    case Fl.Code.more{+a, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = fst(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, e, Sl.Exp.any(), cm, ch}, n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, snd(t, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h2, h)))))
    case Fl.Code.num{+w, +a, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Nt.Num.is_valid(w) && Fl.Atom.fits(a)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(u, left), g2)
      atom.local(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}), fs,
        snd(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), he,
        +e => +env2 => +n2 => h => +h2 => +l => gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}, n2, fs,
          code.gen(u, left, env2, k, n2, y, st, ps, fs, fe, named, snd(t1, Fl.Code.fits(u, left), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          code.gen(v, left, env2, k, n2, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          ch => cm => g => g3 => (fst(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), (h, ({==}, (g, g3))))))
    case Fl.Code.len{+a, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +e = Sl.Atom.exp(env, a)
      +t2 = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g2), he)
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Size.ins(e, Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), 1n+n, n, fs,
        code.gen(u, left, env2, k, 1n+n, y, st, ps, fs, fe, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
        code.gen(v, left, env, k, 1n+n, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), E.env.more(env, n, 1n+n, E.le.up(1n, n), he), exp.next(k, n, hk)),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (({==}, (ha, {==})), ((ha, ({==}, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.size(), 2n, {==}), ({==}, (E.lt.one(n), ({==}, (h2, h)))))))))))
    case Fl.Code.at{+a, +x, +i, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +m = Nat.sub(left, Fl.Row.room())
      +t0 = Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i)
      +t1 = t0 && Nat.is_le(Fl.Row.room(), left)
      +t2 = t1 && Fl.Code.fits(u, m)
      +g2 = fst(t2, Fl.Code.fits(v, m), fits)
      +g0 = {fst(t0, Nat.is_le(Fl.Row.room(), left), fst(t1, Fl.Code.fits(u, m), g2)) : V.T(Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i))}
      +hi = E.atom.ok(i, env, n, snd(Fl.Atom.fits(a) && Fl.Atom.fits(x), Fl.Atom.fits(i), g0), he)
      +g02 = {fst(Fl.Atom.fits(a) && Fl.Atom.fits(x), Fl.Atom.fits(i), g0) : V.T(Fl.Atom.fits(a) && Fl.Atom.fits(x))}
      +hx = E.atom.ok(x, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(x), g02), he)
      +g01 = {fst(Fl.Atom.fits(a), Fl.Atom.fits(x), g02) : V.T(Fl.Atom.fits(a))}
      +ha = E.atom.ok(a, env, n, g01, he)
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d, n, n, fs,
        gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), 1n+n, n, fs,
          code.gen(u, m, env2, k, 1n+n, y, st, ps, fs, fe, named, snd(t1, Fl.Code.fits(u, m), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
          code.gen(v, m, env, k, 1n+n, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, m), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), E.env.more(env, n, 1n+n, E.le.up(1n, n), he), exp.next(k, n, hk)),
          +ch => +cm => +h => +h2 => Ac.look(x, z => V.Ins.ok(z, n, fs), env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, ((ha, (hx, (hi, Unit{}))), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.at(), 3n, {==}), ({==}, (E.lt.one(n), ({==}, (h2, h)))))), ((ha, (hi, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.near.at(), 2n, {==}), ({==}, (E.lt.one(n), ({==}, (h2, h)))))))), i => h => h)
    case Fl.Code.put{+a, +x, +i, +w, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +m = Nat.sub(left, Fl.Put.room())
      +t0 = Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i) && Fl.Atom.fits(w)
      +t1 = t0 && Nat.is_le(Fl.Put.room(), left)
      +t2 = t1 && Fl.Code.fits(u, m)
      +g2 = fst(t2, Fl.Code.fits(v, m), fits)
      +g0 = {fst(t0, Nat.is_le(Fl.Put.room(), left), fst(t1, Fl.Code.fits(u, m), g2)) : V.T(Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i) && Fl.Atom.fits(w))}
      +hw = E.atom.ok(w, env, n, snd(Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i), Fl.Atom.fits(w), g0), he)
      +g03 = {fst(Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i), Fl.Atom.fits(w), g0) : V.T(Fl.Atom.fits(a) && Fl.Atom.fits(x) && Fl.Atom.fits(i))}
      +hi = E.atom.ok(i, env, n, snd(Fl.Atom.fits(a) && Fl.Atom.fits(x), Fl.Atom.fits(i), g03), he)
      +g02 = {fst(Fl.Atom.fits(a) && Fl.Atom.fits(x), Fl.Atom.fits(i), g03) : V.T(Fl.Atom.fits(a) && Fl.Atom.fits(x))}
      +hx = E.atom.ok(x, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(x), g02), he)
      +g01 = {fst(Fl.Atom.fits(a), Fl.Atom.fits(x), g02) : V.T(Fl.Atom.fits(a))}
      +ha = E.atom.ok(a, env, n, g01, he)
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      gen.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d, n, n, fs,
        gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), 1n+n, n, fs,
          code.gen(u, m, env2, k, 1n+n, y, st, ps, fs, fe, named, snd(t1, Fl.Code.fits(u, m), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
          code.gen(v, m, env, k, 1n+n, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, m), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), E.env.more(env, n, 1n+n, E.le.up(1n, n), he), exp.next(k, n, hk)),
          +ch => +cm => +h => +h2 => Ac.write(x, z => V.Ins.ok(z, n, fs), env, a, i, w, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}, ((ha, (hx, (hw, (hi, Unit{})))), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.put(), 4n, {==}), ({==}, (E.lt.one(n), ({==}, (h2, h)))))), ((ha, (hi, (hw, Unit{}))), (C.call(y, st, ps, fs, fe, Sl.Rt.near.put(), 3n, {==}), ({==}, (E.lt.one(n), ({==}, (h2, h)))))))), i => h => h)
    case Fl.Code.test{+r, +a, +b, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Fl.Atom.fits(a) && Fl.Atom.fits(b)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(u, left), g2)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, snd(t1, Fl.Code.fits(u, left), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, snd(t2, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (E.atom.ok(b, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (h, h2)))))
    case Fl.Code.ret{+a}:
      C.give.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, fs, fe, E.atom.ok(a, env, n, fits, he), hk)
    case Fl.Code.eval{+a}:
      C.eval.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, fs, fe, E.atom.ok(a, env, n, fits, he), hk)
    case Fl.Code.app{+d, +f, +x}:
      C.app.ok(Sl.Atom.exp(env, f), d, Sl.Atom.exp(env, x), k, n, y, st, ps, fs, fe, E.atom.ok(f, env, n, fst(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he),
        E.atom.ok(x, env, n, snd(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he), hk)
    case Fl.Code.apply{+t, +f, +p}:
      ((E.atom.ok(f, env, n, fst(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (E.atom.ok(p, env, n, snd(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (hk, Unit{}))), apply.in(t, y, st, ps, fs, fe))
    case Fl.Code.jump{+f, +as}:
      jump.ok(f, as, env, k, n, y, st, ps, fs, fe, named, fits, jumps, he, hk)
    case Fl.Code.min{+a, +b}:
      ((E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), (E.atom.ok(b, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), Unit{})),
        (C.call(y, st, ps, fs, fe, Sl.Rt.min(), 2n, {==}), ({==}, (E.lt.one(n), ({==}, ({==}, C.give.ok(Nt.Exp.loc{n}, k, 1n+n, y, st, ps, fs, fe, E.lt.one(n), exp.next(k, n, hk))))))))
    case Fl.Code.stuck{}:
      {==}
