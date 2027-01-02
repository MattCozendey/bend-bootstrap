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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2

# Codes with their room
# ---------------------

# the instructions of g, which has bound n locals
def more.up(env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(env, ( 1n+n)):
  E.env.more(env, n, 1n+n, L.le.up(1n, n), he)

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

# Arms
# ----

def fields.ok(r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n), +hc: V.Ins.ok(c, Nat.add(r, n), fs)) ->
  V.Ins.ok(Sl.Ins.fields(r, k, e, i, c), n, fs):
  match r:
    case 0n:
      hc
    case 1n+(+p):
      (he, fields.ok(p, k, e, 1n+i, c, 1n+n, fs, E.exp.more(e, n, 1n+n, L.le.up(1n, n), he), (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), K.add.succ(p, n)) : V.Ins.ok(c, _, fs); hc)))

def half.ok(d: Bool, +l: Nat, +n: Nat, +h: K.Yes(Nat.is_lt(l, n))) -> V.Exp.ok(Sl.Exp.half(l, d), n):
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
  Gen.ok(Sl.Gen.with(go(Te.with.locs2(r, n, env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)), n, fs):
  +env2 = Te.with.locs2(r, n, env)
  +n2 = Nat.add(r, n)
  +l = L.le.up(r, n)
  gen.with(go(env2, n2), 0n, c => Sl.Ins.fields(r, k, e, 0n, c), n2, n, fs,
    hgo(env2, n2, E.env.with(Sl.Exp.locs(r, n, Nil{}), env, n2, E.exps.locs(r, n, n2, Nil{}, K.le.refl(n2), Unit{}), E.env.more(env, n, n2, l, hv)), l),
    c => h => fields.ok(r, k, e, 0n, c, n, fs, he, h))

def env.next(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Te2.snoc.loc(env, n), 1n+n):
  E.env.snoc(env, Nt.Exp.loc{n}, 1n+n, more.up(env, n, he), A.lt.next(n))

def Leaf(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Te.fix.ptr(l, c)

def Halves(+l: Nat) -> Nt.Ins -> Nt.Ins:
  c => Te.let.half(l, c)

def node.with(g: Sl.Gen, +l: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +hl: K.Yes(Nat.is_lt(l, n)), h: Gen.ok(g, 2n+n, fs)) -> Gen.ok(Sl.Gen.with(g, 0n, Halves(l)), n, fs):
  match g:
    case Sl.Gen{_, _}:
      (half.ok(True{}, l, n, hl), (half.ok(False{}, l, 1n+n, E.exp.more(Nt.Exp.loc{l}, n, 1n+n, L.le.up(1n, n), hl)), h))

def node.let(g: Sl.Gen, +e: Nt.Exp, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n), h: Gen.ok(g, 3n+n, fs)) -> Gen.ok(Sl.Gen.with(Sl.Gen.with(g, 0n, Halves(n)), 0n, c => Nt.Ins.let{e, c}), n, fs):
  match g:
    case Sl.Gen{_, _}:
      (he, (half.ok(True{}, n, 1n+n, A.lt.next(n)), (half.ok(False{}, n, 2n+n, K.lt.two(n)), h)))

# the environment with two more locals
def env.both(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Te.with.loc2(n, env), 2n+n):
  env.next(Te2.snoc.loc(env, n), 1n+n, env.next(env, n, he))

def leaf.with(g: Sl.Gen, +l: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +sees: K.Yes(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())), +hl: K.Yes(Nat.is_lt(l, n)), h: Gen.ok(g, 1n+n, fs)) -> Gen.ok(Sl.Gen.with(g, Sl.Row.most(), Leaf(l)), n, fs):
  match g:
    case Sl.Gen{_, _}:
      ({==}, (hl, ({==}, (hl, ((hl, Unit{}), (sees, h))))))

def leaf.let(g: Sl.Gen, +e: Nt.Exp, +n: Nat, +fs: List<&2, Nt.Fun>, +sees: K.Yes(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())), +he: V.Exp.ok(e, n), h: Gen.ok(g, 2n+n, fs)) ->
  Gen.ok(Sl.Gen.with(Sl.Gen.with(g, Sl.Row.most(), Leaf(n)), 0n, c => Nt.Ins.let{e, c}), n, fs):
  match g:
    case Sl.Gen{_, _}:
      +hl = A.lt.next(n)
      (he, ({==}, (hl, ({==}, (hl, ((hl, Unit{}), (sees, h)))))))

def arm.gen(s: Sl.Fields, t: Sl.Tree, +e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>, +sees: K.Yes(Nt.Call.is_valid(Sl.Rt.leaf(), 1n, fs, V.Depths(), Nt.Call.limit())),
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, fs)) ->
  Gen.ok(Sl.Arm.gen(s, t, r, k, e, n, env, go), n, fs):
  match t:
    case Sl.Tree.none{}:
      {\{Sl.Fields.load: \{Nt.Exp.loc: +l => he2 => hgo(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, E.env.with(Sl.Exp.loads(r, l, 0n), env, n, E.exps.loads(r, l, 0n, n, he2), hv), K.le.refl(n)); \{Nt.Exp.imm: w => he2 => arm.let(r, k, Nt.Exp.imm{w}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.reg: i => he2 => arm.let(r, k, Nt.Exp.reg{i}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.load: a => i => he2 => arm.let(r, k, Nt.Exp.load{a, i}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.field: j => a => i => he2 => arm.let(r, k, Nt.Exp.field{j, a, i}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.byte: a => b => he2 => arm.let(r, k, Nt.Exp.byte{a, b}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.op: o => a => b => he2 => arm.let(r, k, Nt.Exp.op{o, a, b}, n, env, go, fs, he2, hv, hgo); \{Nt.Exp.if: o => a => b => u => v => he2 => arm.let(r, k, Nt.Exp.if{o, a, b, u, v}, n, env, go, fs, he2, hv, hgo); \{}}}}}}}}}; \{Sl.Fields.let: e0 => he2 => arm.let(r, k, e0, n, env, go, fs, he2, hv, hgo); \{}}} : @s2: Sl.Fields -> @e2: Nt.Exp -> @+he2: V.Exp.ok(e2, n) -> Gen.ok(Sl.Arm.gen(s2, Sl.Tree.none{}, r, k, e2, n, env, go), n, fs)}(s, e, he)
    case Sl.Tree.leaf{}:
      +t4 = Te2.snoc.loc(env, n)
      +t3 = L.le.up(2n, n)
      +t2 = Te.snoc.loc(env, n)
      +t1 = env.next(env, 1n+n, more.up(env, n, hv))
      {\{Sl.Fields.load: \{Nt.Exp.loc: l3 => he4 => leaf.with(go(t4, 1n+n), l3, n, fs, sees, he4, hgo(t4, 1n+n, env.next(env, n, hv), L.le.up(1n, n))); \{Nt.Exp.imm: w3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.imm{w3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.reg: i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.reg{i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.load: x2 => i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.load{x2, i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.field: j3 => x2 => i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.field{j3, x2, i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.byte: x2 => b3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.byte{x2, b3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.op: o3 => x2 => b3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.op{o3, x2, b3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.if: o3 => x2 => b3 => u3 => v3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.if{o3, x2, b3, u3, v3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{}}}}}}}}}; \{Sl.Fields.let: \{Nt.Exp.loc: l3 => he4 => leaf.with(go(t4, 1n+n), l3, n, fs, sees, he4, hgo(t4, 1n+n, env.next(env, n, hv), L.le.up(1n, n))); \{Nt.Exp.imm: w3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.imm{w3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.reg: i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.reg{i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.load: x2 => i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.load{x2, i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.field: j3 => x2 => i3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.field{j3, x2, i3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.byte: x2 => b3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.byte{x2, b3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.op: o3 => x2 => b3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.op{o3, x2, b3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{Nt.Exp.if: o3 => x2 => b3 => u3 => v3 => he4 => leaf.let(go(t2, 2n+n), Nt.Exp.if{o3, x2, b3, u3, v3}, n, fs, sees, he4, hgo(t2, 2n+n, t1, t3)); \{}}}}}}}}}; \{}}} : @s4: Sl.Fields -> @e4: Nt.Exp -> @+he4: V.Exp.ok(e4, n) -> Gen.ok(Sl.Arm.gen(s4, Sl.Tree.leaf{}, r, k, e4, n, env, go), n, fs)}(s, e, he)
    case Sl.Tree.node{}:
      +t8 = Te.with.loc2(n, env)
      +t7 = L.le.up(3n, n)
      +t6 = Te.with.loc(n, env)
      +t5 = env.both(env, 1n+n, more.up(env, n, hv))
      {\{Sl.Fields.load: \{Nt.Exp.loc: l2 => he3 => node.with(go(t8, 2n+n), l2, n, fs, he3, hgo(t8, 2n+n, env.both(env, n, hv), L.le.up(2n, n))); \{Nt.Exp.imm: w2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.imm{w2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.reg: i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.reg{i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.load: x => i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.load{x, i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.field: j2 => x => i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.field{j2, x, i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.byte: x => b2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.byte{x, b2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.op: o2 => x => b2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.op{o2, x, b2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.if: o2 => x => b2 => u2 => v2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.if{o2, x, b2, u2, v2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{}}}}}}}}}; \{Sl.Fields.let: \{Nt.Exp.loc: l2 => he3 => node.with(go(t8, 2n+n), l2, n, fs, he3, hgo(t8, 2n+n, env.both(env, n, hv), L.le.up(2n, n))); \{Nt.Exp.imm: w2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.imm{w2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.reg: i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.reg{i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.load: x => i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.load{x, i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.field: j2 => x => i2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.field{j2, x, i2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.byte: x => b2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.byte{x, b2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.op: o2 => x => b2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.op{o2, x, b2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{Nt.Exp.if: o2 => x => b2 => u2 => v2 => he3 => node.let(go(t6, 3n+n), Nt.Exp.if{o2, x, b2, u2, v2}, n, fs, he3, hgo(t6, 3n+n, t5, t7)); \{}}}}}}}}}; \{}}} : @s3: Sl.Fields -> @e3: Nt.Exp -> @+he3: V.Exp.ok(e3, n) -> Gen.ok(Sl.Arm.gen(s3, Sl.Tree.node{}, r, k, e3, n, env, go), n, fs)}(s, e, he)

def atom.local(a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +fs: List<&2, Nt.Fun>,
  h: K.Yes(Fl.Atom.fits(a)), +hv: E.Env.ok(env, n),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> V.Exp.ok(e2, n2) -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(e2, env2, n2), n2, fs)) ->
  Gen.ok(Sl.Atom.local(a, env, n, go), n, fs):
  match a:
    case Fl.Atom.loc{+i}:
      {\{Nt.Exp.load: x => j => he2 => (+env22 = Sl.Env.set(env, i, Nt.Exp.loc{n}); +l = L.le.up(1n, n); gen.with(go(Nt.Exp.loc{n}, env22, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c}, 1n+n, n, fs, hgo(Nt.Exp.loc{n}, env22, 1n+n, A.lt.next(n), E.env.set(env, i, Nt.Exp.loc{n}, 1n+n, E.env.more(env, n, 1n+n, l, hv), A.lt.next(n)), l), c => h2 => (he2, h2))); \{Nt.Exp.loc: l => he2 => hgo(Nt.Exp.loc{l}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.imm: w => he2 => hgo(Nt.Exp.imm{w}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.reg: j => he2 => hgo(Nt.Exp.reg{j}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.field: k => x => j => he2 => hgo(Nt.Exp.field{k, x, j}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.byte: a2 => b => he2 => hgo(Nt.Exp.byte{a2, b}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.op: o => a2 => b => he2 => hgo(Nt.Exp.op{o, a2, b}, env, n, he2, hv, K.le.refl(n)); \{Nt.Exp.if: o => a2 => b => u => v2 => he2 => hgo(Nt.Exp.if{o, a2, b, u, v2}, env, n, he2, hv, K.le.refl(n)); \{}}}}}}}}} : @e3: Nt.Exp -> @+he2: V.Exp.ok(e3, n) -> Gen.ok(Sl.Exp.local(e3, i, env, n, go), n, fs)}(Sl.Env.at(env, i), E.env.at(env, i, n, hv))
    case Fl.Atom.imm{+v}:
      hgo(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, E.wd.of(v, h), hv, K.le.refl(n))

# Environments that grow
# ----------------------

# one more value, in the next local
def exp.next(+k: Nt.Exp, +n: Nat, h: V.Exp.ok(k, n)) -> V.Exp.ok(k, 1n+n):
  E.exp.more(k, n, 1n+n, L.le.up(1n, n), h)

def exp.next2(+k: Nt.Exp, +n: Nat, h: V.Exp.ok(k, n)) -> V.Exp.ok(k, 2n+n):
  E.exp.more(k, n, 2n+n, L.le.up(2n, n), h)

# the two words of the pair in the next local
def env.pair(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Te.with.loads(n, env), 1n+n):
  E.env.with(Sl.Exp.loads(2n, n, 0n), env, 1n+n, (A.lt.next(n), (A.lt.next(n), Unit{})), more.up(env, n, he))

# Parts of the tests
# ------------------

# the words of a jump, with the frame
def then.length(as: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp) -> {List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, as, [k])) == 1n+List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %then.length(rest, env, k) : {1n+List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, rest, [k])) == 1n+_ : Nat}
      {==}

# Codes
# -----

def code.gen(c: Fl.Code, +left: Nat, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: K.Yes(Fl.Code.fits(c, left)), +jumps: K.Yes(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))), +he: E.Env.ok(env, n), +hk: V.Exp.ok(k, n)) ->
  Gen.ok(Sl.Code.gen(c, env, k, n), n, fs):
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      +m = Nat.sub(left, 2n)
      +t = Fl.Op.fits(Fl.Op.whole{x}) && Nat.is_le(2n, left)
      gen.with(Sl.Code.gen(d, Te.snoc.loc(env, n), k, 2n+n), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, x), n, i), 2n+n, n, fs,
        code.gen(d, m, Te.snoc.loc(env, n), k, 2n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, E.env.snoc(env, Nt.Exp.loc{1n+n}, 2n+n, E.env.more(env, n, 2n+n, L.le.up(2n, n), he), A.lt.next(1n+n)), exp.next2(k, n, hk)),
        i => h => C.whole.ok(x, env, i, n, fs, K.and.l(Fl.Op.fits(Fl.Op.whole{x}), Nat.is_le(2n, left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      +t4: Fl.Op = Fl.Op.tup{q_o, a_o, b_o}
      +m = Nat.sub(left, Fl.Op.room(t4))
      +t = Fl.Op.fits(t4) && Nat.is_le(Fl.Op.room(t4), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t4), i => Sl.Op.ins(t4, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t4, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t4), Nat.is_le(Fl.Op.room(t4), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      +t5: Fl.Op = Fl.Op.con{a_o, b_o}
      +m = Nat.sub(left, Fl.Op.room(t5))
      +t = Fl.Op.fits(t5) && Nat.is_le(Fl.Op.room(t5), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t5), i => Sl.Op.ins(t5, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t5, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t5), Nat.is_le(Fl.Op.room(t5), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      +t6: Fl.Op = Fl.Op.ctor{k_o, as_o}
      +m = Nat.sub(left, Fl.Op.room(t6))
      +t = Fl.Op.fits(t6) && Nat.is_le(Fl.Op.room(t6), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t6), i => Sl.Op.ins(t6, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t6, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t6), Nat.is_le(Fl.Op.room(t6), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      +t7: Fl.Op = Fl.Op.fun{f_o, as_o}
      +m = Nat.sub(left, Fl.Op.room(t7))
      +t = Fl.Op.fits(t7) && Nat.is_le(Fl.Op.room(t7), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t7), i => Sl.Op.ins(t7, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t7, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t7), Nat.is_le(Fl.Op.room(t7), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      +t8: Fl.Op = Fl.Op.exp{f_o, as_o}
      +m = Nat.sub(left, Fl.Op.room(t8))
      +t = Fl.Op.fits(t8) && Nat.is_le(Fl.Op.room(t8), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t8), i => Sl.Op.ins(t8, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t8, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t8), Nat.is_le(Fl.Op.room(t8), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      +t9: Fl.Op = Fl.Op.prim{p_o, a_o, b_o}
      +m = Nat.sub(left, Fl.Op.room(t9))
      +t = Fl.Op.fits(t9) && Nat.is_le(Fl.Op.room(t9), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t9), i => Sl.Op.ins(t9, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t9, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t9), Nat.is_le(Fl.Op.room(t9), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      +t10: Fl.Op = Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}
      +m = Nat.sub(left, Fl.Op.room(t10))
      +t = Fl.Op.fits(t10) && Nat.is_le(Fl.Op.room(t10), left)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Op.room(t10), i => Sl.Op.ins(t10, env, n, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(t10, env, i, n, y, st, ps, fs, fe, K.and.l(Fl.Op.fits(t10), Nat.is_le(Fl.Op.room(t10), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.push{+f, +as, +d}:
      +m = Nat.sub(left, Fl.Frame.room(as))
      +t = Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left)
      gen.with(Te.gen.loc(d, env, n), Te.add.of2(as),
        i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Te.add.of2(as), f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, 1n+n, n, fs,
        code.gen(d, m, env, Nt.Exp.loc{n}, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, more.up(env, n, he), A.lt.next(n)),
        i => h => C.push.ok(as, env, k, f, i, n, fs, K.and.l(Fl.Atoms.hold(as, 2n), Nat.is_le(Fl.Frame.room(as), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he, hk, h))
    case Fl.Code.open{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he)
      gen.with(Sl.Code.gen(d, Te.with.locs(n, env), k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, 2n+n, n, fs,
        code.gen(d, left, Te.with.locs(n, env), k, 2n+n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, E.env.with(Sl.Exp.locs(2n, n, Nil{}), env, 2n+n, (K.lt.two(n), (A.lt.next(1n+n), Unit{})), E.env.more(env, n, 2n+n, L.le.up(2n, n), he)), exp.next2(k, n, hk)),
        i => h => ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.head(), 1n, {==}), ((exp.next(e, n, ha), Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.tail(), 1n, {==}), h)))))
    case Fl.Code.split{+q, +a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Te.is_le.of5(left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Te.is_le.of5(left), K.and.l(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Te.gen.with(d, n, env, k), Fl.Split.room(),
        i => Sl.Ins.pair(e, Te2.if.first(q, n, i)), 1n+n, n, fs,
        code.gen(d, m, Te.with.loads(n, env), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.split(), 1n, {==}), (C.first.ok(q), (A.lt.next(n), ({==}, (h, {==})))))))))))
    case Fl.Code.unpair{+a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Te.is_le.of5(left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Te.is_le.of5(left), K.and.l(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Te.with.loc3(n, env), k, 2n+n), Fl.Split.room(),
        i => Sl.Ins.pair(e, Te2.let.flag(n, i)), 2n+n, n, fs,
        code.gen(d, m, Te.with.loc3(n, env), k, 2n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, E.env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env, 2n+n, (A.lt.next(1n+n), (K.lt.two(n), (K.lt.two(n), Unit{}))), E.env.more(env, n, 2n+n, L.le.up(2n, n), he)), exp.next2(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.split(), 1n, {==}), (({==}, (A.lt.next(n), ({==}, ({==}, {==})))), h))))))))
    case Fl.Code.pair{+q, +a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Te.gen.with(d, n, env, k), 0n,
        i => Nt.Ins.let{e, Te2.if.first(q, n, i)}, 1n+n, n, fs,
        code.gen(d, left, Te.with.loads(n, env), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), (C.first.ok(q), (A.lt.next(n), ({==}, (h, {==}))))))
    case Fl.Code.data{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Te2.if.data(e, i), n, n, fs,
        code.gen(d, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.rfl{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Te2.if.rfl(e, i), n, n, fs,
        code.gen(d, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.mat{+a, +j, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = K.and.l(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Te2.if.lab(j, e, ch, cm), n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(v, left), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h, ({==}, (ha, ({==}, (h2, {==})))))))))
    case Fl.Code.norm{+a, +d}:
      +m = Nat.sub(left, Fl.Norm.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), K.and.l(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Te.gen.snoc(d, env, n, k), Fl.Norm.room(), i => Sl.Ins.norm(e, i), 1n+n, n, fs,
        code.gen(d, m, Te2.snoc.loc(env, n), k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), (C.call(y, st, ps, fs, fe, Sl.Rt.norm(), 1n, {==}), h)))))))
    case Fl.Code.arm{+a, +j, +r, +u, +o, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +w = Fl.Arm.room(j, r)
      +left1 = Nat.sub(left, w)
      +t12 = Fl.Code.fits(u, left1)
      +t0 = Fl.Atom.fits(a) && Nat.is_le(w, left)
      +t1 = t0 && t12
      +t2 = t1 && Fl.Code.fits(o, left)
      +g2 = K.and.l(t2, Fl.Code.fits(v, left), fits)
      +g1 = K.and.l(t1, Fl.Code.fits(o, left), g2)
      +j1 = Fs.Code.jumps(u, bs) && Fs.Code.jumps(o, bs)
      +i1 = K.and.l(j1, Fs.Code.jumps(v, bs), jumps)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Nat.is_le(w, left), K.and.l(t0, t12, g1)), he)
      +t11 = seen.ok(Sl.Tree.named(j), e, n, ha)
      {\{Sl.Gen: c2 => _ => \{Sl.Gen: d2 => _ => \{Sl.Gen: u2 => _ => +a2 => b2 => +e2 => By.bool(Te.is_exact.of2(j, o, v, a, r), only => V.Ins.ok(Sl.Arm.ins(only, j, r, Te.seen.named(j, e), c2, d2, u2), n, fs), ({==}, (t11, ({==}, (a2, e2)))), ({==}, (t11, ({==}, (({==}, (t11, ({==}, (a2, b2)))), e2))))); \{}}; \{}}; \{}} : @g4: Sl.Gen -> @h4: Sl.Gen -> @i2: Sl.Gen -> @a2: Gen.ok(g4, n, fs) -> @b2: Gen.ok(h4, n, fs) -> @e2: Gen.ok(i2, n, fs) -> Gen.ok(Sl.Gen.or3(g4, h4, i2, ch => co => cm => Sl.Arm.ins(Te.is_exact.of2(j, o, v, a, r), j, r, Te.seen.named(j, e), ch, co, cm)), n, fs)}(Te.gen.of(j, r, e, n, env, u, k), Sl.Code.gen(o, env, k, n), Sl.Code.gen(v, env, k, n), arm.gen(Te.of.of(j), Sl.Tree.of(j, r), e, r, j, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2), fs, C.call(y, st, ps, fs, fe, Sl.Rt.leaf(), 1n, {==}), ha, he, env2 => +n2 => h => l => code.gen(u, left1, env2, k, n2, y, st, ps, fs, fe, named, K.and.r(t0, t12, g1), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1), h, E.exp.more(k, n, n2, l, hk))), code.gen(o, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t1, Fl.Code.fits(o, left), g2), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1), he, hk), code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, left), fits), K.and.r(j1, Fs.Code.jumps(v, bs), jumps), he, hk))
    case Fl.Code.more{+a, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = K.and.l(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, e, Sl.Exp.any(), cm, ch}, n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t, Fl.Code.fits(v, left), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h2, h)))))
    case Fl.Code.num{+w, +a, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Nt.Num.is_valid(w) && Fl.Atom.fits(a)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = K.and.l(t2, Fl.Code.fits(v, left), fits)
      +g1 = K.and.l(t1, Fl.Code.fits(u, left), g2)
      atom.local(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}), fs,
        K.and.r(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), he,
        e => +env2 => +n2 => h => +h2 => +l => gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}, n2, fs,
          code.gen(u, left, env2, k, n2, y, st, ps, fs, fe, named, K.and.r(t1, Fl.Code.fits(u, left), g2), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          code.gen(v, left, env2, k, n2, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, left), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          ch => cm => g => g3 => (K.and.l(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), (h, ({==}, (g, g3))))))
    case Fl.Code.len{+a, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +e = Sl.Atom.exp(env, a)
      +t2 = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g2 = K.and.l(t2, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(u, left), g2), he)
      +env2 = Te2.snoc.loc(env, n)
      gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Size.ins(e, Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}), 1n+n, n, fs,
        code.gen(u, left, env2, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(u, left), g2), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
        code.gen(v, left, env, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, left), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), more.up(env, n, he), exp.next(k, n, hk)),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (({==}, (ha, {==})), ((ha, ({==}, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.size(), 2n, {==}), ({==}, (A.lt.next(n), ({==}, (h2, h)))))))))))
    case Fl.Code.at{+a, +x, +i, +u, +v}:
      +t14 = Fl.Atom.fits(x)
      +t13 = Fl.Atom.fits(a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +m = Nat.sub(left, Fl.Row.room())
      +t0 = t13 && t14 && Fl.Atom.fits(i)
      +t1 = t0 && Te.is_le.of4(left)
      +t2 = t1 && Fl.Code.fits(u, m)
      +g2 = K.and.l(t2, Fl.Code.fits(v, m), fits)
      +g0 = {K.and.l(t0, Te.is_le.of4(left), K.and.l(t1, Fl.Code.fits(u, m), g2)) : K.Yes(t13 && t14 && Fl.Atom.fits(i))}
      +hi = E.atom.ok(i, env, n, K.and.r(t13 && t14, Fl.Atom.fits(i), g0), he)
      +g02 = {K.and.l(t13 && t14, Fl.Atom.fits(i), g0) : K.Yes(t13 && t14)}
      +hx = E.atom.ok(x, env, n, K.and.r(t13, t14, g02), he)
      +g01 = {K.and.l(t13, t14, g02) : K.Yes(t13)}
      +ha = E.atom.ok(a, env, n, g01, he)
      +env2 = Te2.snoc.loc(env, n)
      gen.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Te.if.none(n, cm, ch))), Sl.Row.most(), d => d, n, n, fs,
        gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Te.if.none(n, cm, ch)), 1n+n, n, fs,
          code.gen(u, m, env2, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t1, Fl.Code.fits(u, m), g2), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
          code.gen(v, m, env, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, m), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), more.up(env, n, he), exp.next(k, n, hk)),
          ch => cm => +h => +h2 => Ac.look(x, z => V.Ins.ok(z, n, fs), env, a, i, Te.if.none(n, cm, ch), ((ha, (hx, (hi, Unit{}))), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.at(), 3n, {==}), ({==}, (A.lt.next(n), ({==}, (h2, h)))))), ((ha, (hi, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.near.at(), 2n, {==}), ({==}, (A.lt.next(n), ({==}, (h2, h)))))))), i => h => h)
    case Fl.Code.put{+a, +x, +i, +w, +u, +v}:
      +t17 = Fl.Atom.fits(i)
      +t16 = Fl.Atom.fits(x)
      +t15 = Fl.Atom.fits(a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +m = Nat.sub(left, Fl.Put.room())
      +t0 = t15 && t16 && t17 && Fl.Atom.fits(w)
      +t1 = t0 && Te.is_le.of2(left)
      +t2 = t1 && Fl.Code.fits(u, m)
      +g2 = K.and.l(t2, Fl.Code.fits(v, m), fits)
      +g0 = {K.and.l(t0, Te.is_le.of2(left), K.and.l(t1, Fl.Code.fits(u, m), g2)) : K.Yes(t15 && t16 && t17 && Fl.Atom.fits(w))}
      +hw = E.atom.ok(w, env, n, K.and.r(t15 && t16 && t17, Fl.Atom.fits(w), g0), he)
      +g03 = {K.and.l(t15 && t16 && t17, Fl.Atom.fits(w), g0) : K.Yes(t15 && t16 && t17)}
      +hi = E.atom.ok(i, env, n, K.and.r(t15 && t16, t17, g03), he)
      +g02 = {K.and.l(t15 && t16, t17, g03) : K.Yes(t15 && t16)}
      +hx = E.atom.ok(x, env, n, K.and.r(t15, t16, g02), he)
      +g01 = {K.and.l(t15, t16, g02) : K.Yes(t15)}
      +ha = E.atom.ok(a, env, n, g01, he)
      +env2 = Te2.snoc.loc(env, n)
      gen.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Te.if.none(n, cm, ch))), Fl.Put.room(), d => d, n, n, fs,
        gen.or2(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Te.if.none(n, cm, ch)), 1n+n, n, fs,
          code.gen(u, m, env2, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t1, Fl.Code.fits(u, m), g2), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), env.next(env, n, he), exp.next(k, n, hk)),
          code.gen(v, m, env, k, 1n+n, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, m), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), more.up(env, n, he), exp.next(k, n, hk)),
          ch => cm => +h => +h2 => Ac.write(x, z => V.Ins.ok(z, n, fs), env, a, i, w, Te.if.none(n, cm, ch), ((ha, (hx, (hw, (hi, Unit{})))), (C.call(y, st, ps, fs, fe, Sl.Rt.tree.put(), 4n, {==}), ({==}, (A.lt.next(n), ({==}, (h2, h)))))), ((ha, (hi, (hw, Unit{}))), (C.call(y, st, ps, fs, fe, Sl.Rt.near.put(), 3n, {==}), ({==}, (A.lt.next(n), ({==}, (h2, h)))))))), i => h => h)
    case Fl.Code.test{+r, +a, +b, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Fl.Atom.fits(a) && Fl.Atom.fits(b)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = K.and.l(t2, Fl.Code.fits(v, left), fits)
      +g1 = K.and.l(t1, Fl.Code.fits(u, left), g2)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, n, fs,
        code.gen(u, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t1, Fl.Code.fits(u, left), g2), K.and.l(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, fs, fe, named, K.and.r(t2, Fl.Code.fits(v, left), fits), K.and.r(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (E.atom.ok(b, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (h, h2)))))
    case Fl.Code.ret{+a}:
      C.give.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, fs, fe, E.atom.ok(a, env, n, fits, he), hk)
    case Fl.Code.eval{+a}:
      +t18 = E.atom.ok(a, env, n, fits, he)
      ({==}, (t18, ({==}, (C.give.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, fs, fe, t18, hk), ({==}, (t18, ({==}, ((C.code.ok(Sl.Atom.exp(env, a), n, t18), ((t18, (hk, Unit{})), C.takes(y, st, ps, fs, fe, 2n, {==}))), ((t18, (hk, Unit{})), C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.eval()}, 2n, {==}))))))))))
    case Fl.Code.app{+d, +f, +x}:
      C.app.ok(Sl.Atom.exp(env, f), d, Sl.Atom.exp(env, x), k, n, y, st, ps, fs, fe, E.atom.ok(f, env, n, K.and.l(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he),
        E.atom.ok(x, env, n, K.and.r(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he), hk)
    case Fl.Code.apply{+t, +f, +p}:
      ((E.atom.ok(f, env, n, K.and.l(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (E.atom.ok(p, env, n, K.and.r(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (hk, Unit{}))), By.bool(t, t3 => K.Yes(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.apply(t3)}, 3n)), C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n, {==}), C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n, {==})))
    case Fl.Code.jump{+f, +as}:
      (E.exps.append(Sl.Atom.exps(env, as), [k], n, E.atoms.ok(as, env, n, fits, he), (hk, Unit{})), (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, as, [k])), 1n+List.length(&2, Fl.Atom, as), then.length(as, env, k)) : K.Yes(Nt.Fun.is_in(fs, f, _)); C.is_in(y, st, ps, fs, fe, f, 1n+List.length(&2, Fl.Atom, as), Fo.jump.in(y, st, ps, named, f, List.length(&2, Fl.Atom, as), jumps))))
    case Fl.Code.min{+a, +b}:
      ((E.atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), (E.atom.ok(b, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), Unit{})),
        (C.call(y, st, ps, fs, fe, Sl.Rt.min(), 2n, {==}), ({==}, (A.lt.next(n), ({==}, ({==}, C.give.ok(Nt.Exp.loc{n}, k, 1n+n, y, st, ps, fs, fe, A.lt.next(n), exp.next(k, n, hk))))))))
    case Fl.Code.stuck{}:
      {==}
