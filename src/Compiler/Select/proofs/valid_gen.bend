# selection: the code of a block is valid
# =======================================
#
# By the structure of the block's code, for any environment whose words are valid.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./find.bend as F
import ./valid.bend as V
import ./valid_env.bend as E
import ./valid_code.bend as C

# Codes with their room
# ---------------------

# the instructions of g, which has bound n locals
def Gen.ok(g: Sl.Gen, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  match g:
    case Sl.Gen{c, _}:
      V.Ins.ok(c, n, F.Prog.funs(y, st, ps))

def gen.with(g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -n2: Nat, -n: Nat, -y: Rt.Layout, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, h: Gen.ok(g, n2, y, st, ps),
  step: @+c: Nt.Ins -> V.Ins.ok(c, n2, F.Prog.funs(y, st, ps)) -> V.Ins.ok(f(c), n, F.Prog.funs(y, st, ps))) -> Gen.ok(Sl.Gen.with(g, m, f), n, y, st, ps):
  match g:
    case Sl.Gen{+c, _}:
      step(c, h)

def gen.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -n: Nat, -y: Rt.Layout, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>,
  a: Gen.ok(g, n, y, st, ps), b: Gen.ok(h, n, y, st, ps),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> V.Ins.ok(c, n, F.Prog.funs(y, st, ps)) -> V.Ins.ok(d, n, F.Prog.funs(y, st, ps)) -> V.Ins.ok(f(c, d), n, F.Prog.funs(y, st, ps))) ->
  Gen.ok(Sl.Gen.or(g, h, f), n, y, st, ps):
  match g h:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      step(c, d, a, b)

def gen.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -n: Nat, -y: Rt.Layout, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>,
  a: Gen.ok(g, n, y, st, ps), b: Gen.ok(h, n, y, st, ps), e: Gen.ok(i, n, y, st, ps),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> @+u: Nt.Ins -> V.Ins.ok(c, n, F.Prog.funs(y, st, ps)) -> V.Ins.ok(d, n, F.Prog.funs(y, st, ps)) -> V.Ins.ok(u, n, F.Prog.funs(y, st, ps)) ->
    V.Ins.ok(f(c, d, u), n, F.Prog.funs(y, st, ps))) -> Gen.ok(Sl.Gen.or3(g, h, i, f), n, y, st, ps):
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

# the environment and the next local of a case of a constructor
def arm.let(+r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, y, st, ps)) ->
  Gen.ok(Sl.Gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)), n, y, st, ps):
  +env2 = Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env)
  +n2 = Nat.add(r, n)
  +l = E.le.up(r, n)
  gen.with(go(env2, n2), 0n, c => Sl.Ins.fields(r, k, e, 0n, c), n2, n, y, st, ps,
    hgo(env2, n2, E.env.with(Sl.Exp.locs(r, n, Nil{}), env, n2, E.exps.locs(r, n, n2, Nil{}, K.le.refl(n2), Unit{}), E.env.more(env, n, n2, l, hv)), l),
    c => h => fields.ok(r, k, e, 0n, c, n, F.Prog.funs(y, st, ps), he, h))

def arm.gen(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n), hgo: @+env2: Sl.Env -> @+n2: Nat -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(env2, n2), n2, y, st, ps)) ->
  Gen.ok(Sl.Arm.gen(s, r, k, e, n, env, go), n, y, st, ps):
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      hgo(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, E.env.with(Sl.Exp.loads(r, l, 0n), env, n, E.exps.loads(r, l, 0n, n, he), hv), K.le.refl(n))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      arm.let(r, k, Nt.Exp.imm{w}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      arm.let(r, k, Nt.Exp.reg{i}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.load{+a, +i}:
      arm.let(r, k, Nt.Exp.load{a, i}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.field{+j, +a, +i}:
      arm.let(r, k, Nt.Exp.field{j, a, i}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.byte{+a, +b}:
      arm.let(r, k, Nt.Exp.byte{a, b}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.op{+o, +a, +b}:
      arm.let(r, k, Nt.Exp.op{o, a, b}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.load{} Nt.Exp.if{+o, +a, +b, +u, +v}:
      arm.let(r, k, Nt.Exp.if{o, a, b, u, v}, n, env, go, y, st, ps, he, hv, hgo)
    case Sl.Fields.let{} +e0:
      arm.let(r, k, e0, n, env, go, y, st, ps, he, hv, hgo)

def arm.ins(only: Bool, +k: List<&2, Word(8n)>, +r: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +he: V.Exp.ok(e, n),
  a: V.Ins.ok(h, n, fs), b: V.Ins.ok(o, n, fs), c: V.Ins.ok(m, n, fs)) -> V.Ins.ok(Sl.Arm.ins(only, k, r, e, h, o, m), n, fs):
  match only:
    case True{}:
      ({==}, (he, ({==}, (a, c))))
    case False{}:
      ({==}, (he, ({==}, (({==}, (he, ({==}, (a, b)))), c))))

# The word of a tested atom
# -------------------------

def exp.local(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +he: V.Exp.ok(e, n), +hv: E.Env.ok(env, n),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> V.Exp.ok(e2, n2) -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(e2, env2, n2), n2, y, st, ps)) ->
  Gen.ok(Sl.Exp.local(e, i, env, n, go), n, y, st, ps):
  match e:
    case Nt.Exp.load{+x, +j}:
      +env2 = Sl.Env.set(env, i, Nt.Exp.loc{n})
      +l = E.le.up(1n, n)
      gen.with(go(Nt.Exp.loc{n}, env2, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c}, 1n+n, n, y, st, ps,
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

def atom.local(a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  h: V.T(Fl.Atom.fits(a)), +hv: E.Env.ok(env, n),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> V.Exp.ok(e2, n2) -> E.Env.ok(env2, n2) -> V.Le(n, n2) -> Gen.ok(go(e2, env2, n2), n2, y, st, ps)) ->
  Gen.ok(Sl.Atom.local(a, env, n, go), n, y, st, ps):
  match a:
    case Fl.Atom.loc{+i}:
      exp.local(Sl.Env.at(env, i), i, env, n, go, y, st, ps, E.env.at(env, i, n, hv), hv, hgo)
    case Fl.Atom.imm{+v}:
      hgo(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, E.wd.of(v, h), hv, K.le.refl(n))

# Environments that grow
# ----------------------

# one more value, in the next local
def env.next(+env: Sl.Env, +n: Nat, he: E.Env.ok(env, n)) -> E.Env.ok(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n):
  E.env.snoc(env, Nt.Exp.loc{n}, 1n+n, E.env.more(env, n, 1n+n, E.le.up(1n, n), he), E.lt.one(n))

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

def jump.ok(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps),
  fits: V.T(Fl.Atoms.fit(as)), jumps: V.T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), List.length(&2, Fl.Atom, as))), he: E.Env.ok(env, n), hk: V.Exp.ok(k, n)) ->
  V.Ins.ok(Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, n, F.Prog.funs(y, st, ps)):
  (E.exps.append(Sl.Atom.exps(env, as), [k], n, E.atoms.ok(as, env, n, fits, he), (hk, Unit{})),
    (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps.then(env, as, [k])), 1n+List.length(&2, Fl.Atom, as), then.length(as, env, k)) : V.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), f, _));
     F.jump.in(y, st, ps, named, f, List.length(&2, Fl.Atom, as), jumps)))

def apply.in(t: Bool, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(t)}, 3n)):
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# Codes
# -----

def code.gen(c: Fl.Code, +left: Nat, +env: Sl.Env, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps),
  +fits: V.T(Fl.Code.fits(c, left)), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))), +he: E.Env.ok(env, n), +hk: V.Exp.ok(k, n)) ->
  Gen.ok(Sl.Code.gen(c, env, k, n), n, y, st, ps):
  match c:
    case Fl.Code.op{+o, +d}:
      +m = Nat.sub(left, Fl.Op.room(o))
      +t = Fl.Op.fits(o) && Nat.is_le(Fl.Op.room(o), left)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(o), i => Sl.Op.ins(o, env, n, i), 1n+n, n, y, st, ps,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => C.op.ok(o, env, i, n, y, st, ps, fst(Fl.Op.fits(o), Nat.is_le(Fl.Op.room(o), left), fst(t, Fl.Code.fits(d, m), fits)), he, h))
    case Fl.Code.push{+f, +as, +d}:
      +m = Nat.sub(left, Fl.Frame.room(as))
      +t = Fl.Atoms.hold(as, 2n) && Nat.is_le(Fl.Frame.room(as), left)
      gen.with(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)),
        i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, 1n+n, n, y, st, ps,
        code.gen(d, m, env, Nt.Exp.loc{n}, 1n+n, y, st, ps, named, snd(t, Fl.Code.fits(d, m), fits), jumps, E.env.more(env, n, 1n+n, E.le.up(1n, n), he), E.lt.one(n)),
        i => h => C.push.ok(as, env, k, f, i, n, F.Prog.funs(y, st, ps), fst(Fl.Atoms.hold(as, 2n), Nat.is_le(Fl.Frame.room(as), left), fst(t, Fl.Code.fits(d, m), fits)), he, hk, h))
    case Fl.Code.open{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, 2n+n, n, y, st, ps,
        code.gen(d, left, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), k, 2n+n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, env.two(env, n, he), exp.next2(k, n, hk)),
        i => h => ((ha, Unit{}), ({==}, ((exp.next(e, n, ha), Unit{}), ({==}, h)))))
    case Fl.Code.split{+q, +a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(),
        i => Sl.Ins.pair(e, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}), 1n+n, n, y, st, ps,
        code.gen(d, m, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, y, st, ps, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), ({==}, (C.first.ok(q), (E.lt.one(n), ({==}, (h, {==})))))))))))
    case Fl.Code.unpair{+a, +d}:
      +m = Nat.sub(left, Fl.Split.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Split.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(),
        i => Sl.Ins.pair(e, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}), 2n+n, n, y, st, ps,
        code.gen(d, m, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), k, 2n+n, y, st, ps, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.quan(env, n, he), exp.next2(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), ({==}, (({==}, (E.lt.one(n), ({==}, ({==}, {==})))), h))))))))
    case Fl.Code.pair{+q, +a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n), 0n,
        i => Nt.Ins.let{e, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}}, 1n+n, n, y, st, ps,
        code.gen(d, left, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), k, 1n+n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, env.pair(env, n, he), exp.next(k, n, hk)),
        i => h => (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), (C.first.ok(q), (E.lt.one(n), ({==}, (h, {==}))))))
    case Fl.Code.data{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.data{}, e, Sl.Exp.any(), i, Sl.Ins.stuck()}, n, n, y, st, ps,
        code.gen(d, left, env, k, n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.rfl{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      gen.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.rfl{}, e, Sl.Exp.any(), i, Sl.Ins.stuck()}, n, n, y, st, ps,
        code.gen(d, left, env, k, n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), jumps, he, hk),
        i => h => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(d, left), fits), he), ({==}, (h, {==})))))
    case Fl.Code.mat{+a, +j, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = fst(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, n, y, st, ps,
        code.gen(u, left, env, k, n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, named, snd(t, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h, ({==}, (ha, ({==}, (h2, {==})))))))))
    case Fl.Code.norm{+a, +d}:
      +m = Nat.sub(left, Fl.Norm.room())
      +t = Fl.Atom.fits(a) && Nat.is_le(Fl.Norm.room(), left)
      +e = Sl.Atom.exp(env, a)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), fst(t, Fl.Code.fits(d, m), fits)), he)
      gen.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), i => Sl.Ins.norm(e, i), 1n+n, n, y, st, ps,
        code.gen(d, m, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, y, st, ps, named, snd(t, Fl.Code.fits(d, m), fits), jumps, env.next(env, n, he), exp.next(k, n, hk)),
        i => h => ({==}, (ha, ({==}, (ha, ((ha, Unit{}), ({==}, h)))))))
    case Fl.Code.arm{+a, +j, +r, +u, +o, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +t2 = t1 && Fl.Code.fits(o, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(o, left), g2)
      +j1 = Fs.Code.jumps(u, bs) && Fs.Code.jumps(o, bs)
      +i1 = fst(j1, Fs.Code.jumps(v, bs), jumps)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g1), he)
      gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), r, j, e, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(v, env, k, n),
        ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, v, a, j, r), j, r, e, ch, co, cm), n, y, st, ps,
        arm.gen(Sl.Fields.of(Nt.Special.of(j)), e, r, j, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2), y, st, ps, ha, he,
          +env2 => +n2 => h => l => code.gen(u, left, env2, k, n2, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g1), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1),
            h, E.exp.more(k, n, n2, l, hk))),
        code.gen(o, left, env, k, n, y, st, ps, named, snd(t1, Fl.Code.fits(o, left), g2), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(o, bs), i1), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, named, snd(t2, Fl.Code.fits(v, left), fits), snd(j1, Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => co => cm => h1 => h2 => h3 => arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, v, a, j, r), j, r, e, ch, co, cm, n, F.Prog.funs(y, st, ps), ha, h1, h2, h3))
    case Fl.Code.more{+a, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t = Fl.Atom.fits(a) && Fl.Code.fits(u, left)
      +g = fst(t, Fl.Code.fits(v, left), fits)
      +ha = E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), he)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, e, Sl.Exp.any(), cm, ch}, n, y, st, ps,
        code.gen(u, left, env, k, n, y, st, ps, named, snd(Fl.Atom.fits(a), Fl.Code.fits(u, left), g), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, named, snd(t, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (ha, ({==}, (h2, h)))))
    case Fl.Code.num{+w, +a, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Nt.Num.is_valid(w) && Fl.Atom.fits(a)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(u, left), g2)
      atom.local(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}), y, st, ps,
        snd(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), he,
        +e => +env2 => +n2 => h => +h2 => +l => gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}, n2, y, st, ps,
          code.gen(u, left, env2, k, n2, y, st, ps, named, snd(t1, Fl.Code.fits(u, left), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          code.gen(v, left, env2, k, n2, y, st, ps, named, snd(t2, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), h2, E.exp.more(k, n, n2, l, hk)),
          ch => cm => g => g3 => (fst(Nt.Num.is_valid(w), Fl.Atom.fits(a), g1), (h, ({==}, (g, g3))))))
    case Fl.Code.test{+r, +a, +b, +u, +v}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t1 = Fl.Atom.fits(a) && Fl.Atom.fits(b)
      +t2 = t1 && Fl.Code.fits(u, left)
      +g2 = fst(t2, Fl.Code.fits(v, left), fits)
      +g1 = fst(t1, Fl.Code.fits(u, left), g2)
      gen.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm}, n, y, st, ps,
        code.gen(u, left, env, k, n, y, st, ps, named, snd(t1, Fl.Code.fits(u, left), g2), fst(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        code.gen(v, left, env, k, n, y, st, ps, named, snd(t2, Fl.Code.fits(v, left), fits), snd(Fs.Code.jumps(u, bs), Fs.Code.jumps(v, bs), jumps), he, hk),
        ch => cm => h => h2 => ({==}, (E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (E.atom.ok(b, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(b), g1), he), (h, h2)))))
    case Fl.Code.ret{+a}:
      C.give.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, E.atom.ok(a, env, n, fits, he), hk)
    case Fl.Code.eval{+a}:
      C.eval.ok(Sl.Atom.exp(env, a), k, n, y, st, ps, E.atom.ok(a, env, n, fits, he), hk)
    case Fl.Code.app{+d, +f, +x}:
      C.app.ok(Sl.Atom.exp(env, f), d, Sl.Atom.exp(env, x), k, n, y, st, ps, E.atom.ok(f, env, n, fst(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he),
        E.atom.ok(x, env, n, snd(Fl.Atom.fits(f), Fl.Atom.fits(x), fits), he), hk)
    case Fl.Code.apply{+t, +f, +p}:
      ((E.atom.ok(f, env, n, fst(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (E.atom.ok(p, env, n, snd(Fl.Atom.fits(f), Fl.Atom.fits(p), fits), he), (hk, Unit{}))), apply.in(t, y, st, ps))
    case Fl.Code.jump{+f, +as}:
      jump.ok(f, as, env, k, n, y, st, ps, named, fits, jumps, he, hk)
    case Fl.Code.min{+a, +b}:
      ((E.atom.ok(a, env, n, fst(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), (E.atom.ok(b, env, n, snd(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), he), Unit{})),
        ({==}, ({==}, (E.lt.one(n), ({==}, ({==}, C.give.ok(Nt.Exp.loc{n}, k, 1n+n, y, st, ps, E.lt.one(n), exp.next(k, n, hk))))))))
    case Fl.Code.stuck{}:
      {==}
