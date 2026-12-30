# selection: the function of a block is valid
# ===========================================
#
# Its code (valid_gen.bend), and what comes before it: the test for room, and the jump
# to the collector.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/head.bend as Nh
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./find.bend as F
import ./valid.bend as V
import ./valid_env.bend as E
import ./valid_code.bend as C
import ./valid_gen.bend as G

# Room
# ----

def Gen.room(g: Sl.Gen) -> Nat:
  match g:
    case Sl.Gen{_, m}:
      m

def room.with(g: Sl.Gen, +m: Nat, -f: Nt.Ins -> Nt.Ins, -r: Nat, e: {Gen.room(g) == r : Nat}) -> {Gen.room(Sl.Gen.with(g, m, f)) == Nat.add(m, r) : Nat}:
  match g:
    case Sl.Gen{_, +k}:
      Equal.cong(Nat, Nat, x => Nat.add(m, x), k, r, e)

def room.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -a: Nat, -b: Nat, e: {Gen.room(g) == a : Nat}, d: {Gen.room(h) == b : Nat}) ->
  {Gen.room(Sl.Gen.or(g, h, f)) == Nat.max(a, b) : Nat}:
  match g h:
    case Sl.Gen{_, +m} Sl.Gen{_, +n}:
      %e : {Nat.max(m, n) == Nat.max(_, b) : Nat}
      %d : {Nat.max(m, n) == Nat.max(m, _) : Nat}
      {==}

def room.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -a: Nat, -b: Nat, -c: Nat, e: {Gen.room(g) == a : Nat}, d: {Gen.room(h) == b : Nat},
  u: {Gen.room(i) == c : Nat}) -> {Gen.room(Sl.Gen.or3(g, h, i, f)) == Nat.max(a, Nat.max(b, c)) : Nat}:
  match g h i:
    case Sl.Gen{_, +m} Sl.Gen{_, +n} Sl.Gen{_, +o}:
      %e : {Nat.max(m, Nat.max(n, o)) == Nat.max(_, Nat.max(b, c)) : Nat}
      %d : {Nat.max(m, Nat.max(n, o)) == Nat.max(m, Nat.max(_, c)) : Nat}
      %u : {Nat.max(m, Nat.max(n, o)) == Nat.max(m, Nat.max(n, _)) : Nat}
      {==}

def room.bind(e: Nt.Exp, +n: Nat, go: Nat -> Nat -> Sl.Gen, -r: Nat, h: @+l: Nat -> @+n2: Nat -> {Gen.room(go(l, n2)) == r : Nat}) -> {Gen.room(Sl.Exp.bind(e, n, go)) == r : Nat}:
  match e:
    case Nt.Exp.loc{+l}:
      h(l, n)
    case Nt.Exp.imm{+w}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.imm{w}, c}, r, h(n, 1n+n))
    case Nt.Exp.reg{+i}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.reg{i}, c}, r, h(n, 1n+n))
    case Nt.Exp.load{+x, +i}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, r, h(n, 1n+n))
    case Nt.Exp.field{+j, +x, +i}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, r, h(n, 1n+n))
    case Nt.Exp.byte{+x, +b}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, r, h(n, 1n+n))
    case Nt.Exp.op{+o, +x, +b}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, r, h(n, 1n+n))
    case Nt.Exp.if{+o, +x, +b, +u, +v}:
      room.with(go(n, 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, r, h(n, 1n+n))

def room.none(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, -a: Nat,
  h: @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(env2, n2)) == a : Nat}) -> {Gen.room(Sl.Arm.gen(s, Sl.Tree.none{}, r, k, e, n, env, go)) == a : Nat}:
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      h(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n)
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.imm{w}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.reg{i}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.load{+u, +i}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.load{u, i}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.field{+j, +u, +i}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.field{j, u, i}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.byte{+u, +b}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.byte{u, b}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.op{+o, +u, +b}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.op{o, u, b}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.load{} Nt.Exp.if{+o, +u, +b, +p, +q}:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, Nt.Exp.if{o, u, b, p, q}, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))
    case Sl.Fields.let{} +e0:
      room.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e0, 0n, c), a, h(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)))

def room.twice(g: Sl.Gen, -f: Nt.Ins -> Nt.Ins, -d: Nt.Ins -> Nt.Ins, -r: Nat, e: {Gen.room(g) == r : Nat}) -> {Gen.room(Sl.Gen.with(Sl.Gen.with(g, 0n, f), 0n, d)) == r : Nat}:
  match g:
    case Sl.Gen{_, _}:
      e

def room.node(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, -a: Nat,
  h: @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(env2, n2)) == a : Nat}) -> {Gen.room(Sl.Arm.gen(s, Sl.Tree.node{}, r, k, e, n, env, go)) == a : Nat}:
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      room.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, G.Halves(l), a, h(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.imm{w}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.reg{i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.load{+x, +i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.field{+j, +x, +i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.byte{+x, +b}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.op{+o, +x, +b}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.load{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      room.with(go(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n), 0n, G.Halves(l), a, h(Sl.Env.with([Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}], env), 2n+n))
    case Sl.Fields.let{} Nt.Exp.imm{+w}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.imm{w}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.reg{+i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.reg{i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.load{+x, +i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.field{+j, +x, +i}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.byte{+x, +b}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.op{+o, +x, +b}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))
    case Sl.Fields.let{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      room.twice(go(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n), G.Halves(n), c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, a, h(Sl.Env.with([Nt.Exp.loc{1n+n}, Nt.Exp.loc{1n+1n+n}], env), 3n+n))

def room.over(g: Sl.Gen, -f: Nt.Ins -> Nt.Ins, -d: Nt.Ins -> Nt.Ins, -r: Nat, e: {Gen.room(g) == r : Nat}) -> {Gen.room(Sl.Gen.with(Sl.Gen.with(g, Sl.Row.most(), f), 0n, d)) == Nat.add(Sl.Row.most(), r) : Nat}:
  match g:
    case Sl.Gen{_, +r0}:
      Equal.cong(Nat, Nat, z => Nat.add(Sl.Row.most(), z), r0, r, e)

def room.leaf(s: Sl.Fields, e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, -r0: Nat,
  h: @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(env2, n2)) == r0 : Nat}) -> {Gen.room(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, k, e, n, env, go)) == Nat.add(Sl.Row.most(), r0) : Nat}:
  match s e:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      room.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), G.Leaf(l), r0, h(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n))
    case Sl.Fields.load{} Nt.Exp.imm{+w}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.imm{w}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.reg{+i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.reg{i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.load{+x, +i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.field{+j, +x, +i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.byte{+x, +b}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.op{+o, +x, +b}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.load{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      room.with(go(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n), Sl.Row.most(), G.Leaf(l), r0, h(Sl.Env.snoc(env, Nt.Exp.loc{n}), 1n+n))
    case Sl.Fields.let{} Nt.Exp.imm{+w}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.imm{w}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.reg{+i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.reg{i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.load{+x, +i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.load{x, i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.field{+j, +x, +i}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.field{j, x, i}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.byte{+x, +b}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.byte{x, b}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.op{+o, +x, +b}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.op{o, x, b}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))
    case Sl.Fields.let{} Nt.Exp.if{+o, +x, +b, +u, +v}:
      room.over(go(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n), G.Leaf(n), c => Nt.Ins.let{Nt.Exp.if{o, x, b, u, v}, c}, r0, h(Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), 2n+n))

# the words that the code of an arm asks for, before its fields
def Tree.room(t: Sl.Tree) -> Nat:
  match t:
    case Sl.Tree.leaf{}:
      Sl.Row.most()
    case _:
      0n

def tree.if(b: Bool) -> {Tree.room(Sl.Tree.if(b, Sl.Tree.leaf{})) == Fl.Arm.room.if(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def tree.none(b: Bool) -> {Tree.room(Sl.Tree.if(b, Sl.Tree.node{})) == 0n : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def tree.room(+k: List<&2, Word(8n)>, r: Nat) -> {Tree.room(Sl.Tree.of(k, r)) == Fl.Arm.room(k, r) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n:
      tree.if(Sd.Name.is_eq(k, Sl.Name.leaf()))
    case 2n:
      tree.none(Sd.Name.is_eq(k, Sl.Name.node()))
    case 3n+_:
      {==}

def room.arm(s: Sl.Fields, t: Sl.Tree, +e: Nt.Exp, +r: Nat, +k: List<&2, Word(8n)>, +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, -a: Nat,
  h: @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(env2, n2)) == a : Nat}) -> {Gen.room(Sl.Arm.gen(s, t, r, k, e, n, env, go)) == Nat.add(Tree.room(t), a) : Nat}:
  match t:
    case Sl.Tree.none{}:
      room.none(s, e, r, k, n, env, go, a, h)
    case Sl.Tree.leaf{}:
      room.leaf(s, e, r, k, n, env, go, a, h)
    case Sl.Tree.node{}:
      room.node(s, e, r, k, n, env, go, a, h)

def room.exp(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, -a: Nat,
  h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(e2, env2, n2)) == a : Nat}) -> {Gen.room(Sl.Exp.local(e, i, env, n, go)) == a : Nat}:
  match e:
    case Nt.Exp.load{+x, +j}:
      room.with(go(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c}, a, h(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n))
    case Nt.Exp.loc{+l}:
      h(Nt.Exp.loc{l}, env, n)
    case Nt.Exp.imm{+w}:
      h(Nt.Exp.imm{w}, env, n)
    case Nt.Exp.reg{+j}:
      h(Nt.Exp.reg{j}, env, n)
    case Nt.Exp.field{+k, +x, +j}:
      h(Nt.Exp.field{k, x, j}, env, n)
    case Nt.Exp.byte{+x, +b}:
      h(Nt.Exp.byte{x, b}, env, n)
    case Nt.Exp.op{+o, +x, +b}:
      h(Nt.Exp.op{o, x, b}, env, n)
    case Nt.Exp.if{+o, +x, +b, +p, +q}:
      h(Nt.Exp.if{o, x, b, p, q}, env, n)

def room.atom(b: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, -a: Nat,
  h: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> {Gen.room(go(e2, env2, n2)) == a : Nat}) -> {Gen.room(Sl.Atom.local(b, env, n, go)) == a : Nat}:
  match b:
    case Fl.Atom.loc{+i}:
      room.exp(Sl.Env.at(env, i), i, env, n, go, a, h)
    case Fl.Atom.imm{+v}:
      h(Nt.Exp.imm{Sl.Wd.of(v)}, env, n)

# a code asks for the words that Flow says
def code.room(c: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +n: Nat) -> {Gen.room(Sl.Code.gen(c, env, k, n)) == Fl.Code.room(c) : Nat}:
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, x), n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), i => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), i => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), i => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), i => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), i => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), i => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.push{+f, +as, +d}:
      room.with(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), Nat.add(2n, List.length(&2, Fl.Atom, as)),
        i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, Fl.Code.room(d), code.room(d, env, Nt.Exp.loc{n}, 1n+n))
    case Fl.Code.open{+a, +d}:
      +e = Sl.Atom.exp(env, a)
      +env2 = Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env)
      room.with(Sl.Code.gen(d, env2, k, 2n+n), 0n, i => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], i}}, Fl.Code.room(d), code.room(d, env2, k, 2n+n))
    case Fl.Code.split{+q, +a, +d}:
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      room.with(Sl.Code.gen(d, env2, k, 1n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}),
        Fl.Code.room(d), code.room(d, env2, k, 1n+n))
    case Fl.Code.unpair{+a, +d}:
      +env2 = Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env)
      room.with(Sl.Code.gen(d, env2, k, 2n+n), Fl.Split.room(), i => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), i}), Fl.Code.room(d), code.room(d, env2, k, 2n+n))
    case Fl.Code.pair{+q, +a, +d}:
      +env2 = Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env)
      room.with(Sl.Code.gen(d, env2, k, 1n+n), 0n, i => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n}, Sl.Exp.any(), i, Sl.Ins.stuck()}},
        Fl.Code.room(d), code.room(d, env2, k, 1n+n))
    case Fl.Code.data{+a, +d}:
      room.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, Fl.Code.room(d), code.room(d, env, k, n))
    case Fl.Code.rfl{+a, +d}:
      room.with(Sl.Code.gen(d, env, k, n), 0n, i => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), i, Sl.Ins.stuck()}, Fl.Code.room(d), code.room(d, env, k, n))
    case Fl.Code.mat{+a, +j, +u, +v}:
      +e = Sl.Atom.exp(env, a)
      room.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), cm, Sl.Ins.stuck()}},
        Fl.Code.room(u), Fl.Code.room(v), code.room(u, env, k, n), code.room(v, env, k, n))
    case Fl.Code.norm{+a, +d}:
      room.with(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), i => Sl.Ins.norm(Sl.Atom.exp(env, a), i), Fl.Code.room(d), code.room(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n))
    case Fl.Code.arm{+a, +j, +r, +u, +o, +v}:
      +e = Sl.Atom.exp(env, a)
      room.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, e, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2)), Sl.Code.gen(o, env, k, n), Sl.Code.gen(v, env, k, n),
        ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, v, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), e), ch, co, cm), Nat.add(Fl.Arm.room(j, r), Fl.Code.room(u)), Fl.Code.room(o), Fl.Code.room(v),
        %tree.room(j, r) : {Gen.room(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, e, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2))) == Nat.add(_, Fl.Code.room(u)) : Nat}
        room.arm(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), e, r, j, n, env, env2 => n2 => Sl.Code.gen(u, env2, k, n2), Fl.Code.room(u), +env2 => +n2 => code.room(u, env2, k, n2)),
        code.room(o, env, k, n), code.room(v, env, k, n))
    case Fl.Code.more{+a, +u, +v}:
      room.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, ch},
        Fl.Code.room(u), Fl.Code.room(v), code.room(u, env, k, n), code.room(v, env, k, n))
    case Fl.Code.num{+w, +a, +u, +v}:
      room.atom(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm}),
        Nat.max(Fl.Code.room(u), Fl.Code.room(v)),
        +e => +env2 => +n2 => room.or(Sl.Code.gen(u, env2, k, n2), Sl.Code.gen(v, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{w}, e, Sl.Exp.any(), ch, cm},
          Fl.Code.room(u), Fl.Code.room(v), code.room(u, env2, k, n2), code.room(v, env2, k, n2)))
    case Fl.Code.len{+a, +u, +v}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      room.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
        Fl.Code.room(u), Fl.Code.room(v), code.room(u, env2, k, 1n+n), code.room(v, env, k, 1n+n))
    case Fl.Code.at{+a, +x, +i, +u, +v}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      room.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Sl.Row.most(), d => d, Nat.max(Fl.Code.room(u), Fl.Code.room(v)),
        room.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
          Fl.Code.room(u), Fl.Code.room(v), code.room(u, env2, k, 1n+n), code.room(v, env, k, 1n+n)))
    case Fl.Code.put{+a, +x, +i, +w, +u, +v}:
      +env2 = Sl.Env.snoc(env, Nt.Exp.loc{n})
      room.with(Sl.Gen.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch})), Fl.Put.room(), d => d, Nat.max(Fl.Code.room(u), Fl.Code.room(v)),
        room.or(Sl.Code.gen(u, env2, k, 1n+n), Sl.Code.gen(v, env, k, 1n+n), ch => cm => Sl.Write.call(x, env, a, i, w, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
          Fl.Code.room(u), Fl.Code.room(v), code.room(u, env2, k, 1n+n), code.room(v, env, k, 1n+n)))
    case Fl.Code.test{+r, +a, +b, +u, +v}:
      room.or(Sl.Code.gen(u, env, k, n), Sl.Code.gen(v, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm},
        Fl.Code.room(u), Fl.Code.room(v), code.room(u, env, k, n), code.room(v, env, k, n))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# The collector
# -------------

# a function of n <= 40 words calls the collector for n words
def collect.in(n: Nat, few: V.Le(n, 40n), +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> V.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.collect(n)}, Nat.add(n, 2n))):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n:
      {==}
    case 33n:
      {==}
    case 34n:
      {==}
    case 35n:
      {==}
    case 36n:
      {==}
    case 37n:
      {==}
    case 38n:
      {==}
    case 39n:
      {==}
    case 40n:
      {==}
    case 41n+(+m):
      K.ff(V.T(Nt.Fun.is_in(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.collect(41n+m)}, Nat.add(41n+m, 2n))), few)

def locs.length(n: Nat, +i: Nat, +es: List<&2, Nt.Exp>) -> {List.length(&2, Nt.Exp, Sl.Exp.locs(n, i, es)) == Nat.add(n, List.length(&2, Nt.Exp, es)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Nt.Exp, Sl.Exp.locs(p, 1n+i, es)), Nat.add(p, List.length(&2, Nt.Exp, es)), locs.length(p, 1n+i, es))

# Functions
# ---------

# the function d of a program is valid: a part of Nt.Fun.all_valid
def Fun.is_valid(d: Nt.Fun, +fs: List<&2, Nt.Fun>) -> Bool:
  match d:
    case Nt.Fun{f, +n, c}:
      Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))

def valid.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>) -> {(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))) == Fun.is_valid(Nt.Fun{f, n, c}, fs) : Bool}:
  +b = Cmp.is_lt(Nat.cmp(n, Nt.Fun.limit())) && Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))
  %K.lt.cmp(n, Nt.Fun.limit()) : {(_ && Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths()))) == Fun.is_valid(Nt.Fun{f, n, c}, fs) : Bool}
  Equal.sym(Bool, Fun.is_valid(Nt.Fun{f, n, c}, fs), b, K.unfold.eq(Fun.is_valid(Nt.Fun{f, n, c}, fs), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b)))

def truth(-b: Bool, h: {b == True{} : Bool}) -> V.T(b):
  h

def truth.is(-b: Bool, h: V.T(b)) -> {b == True{} : Bool}:
  h

def all.eq(d: Nt.Fun, +rest: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) ->
  {Nt.Fun.all_valid(Con{d, rest}, fs, V.Depths()) == Bool.and(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths())) : Bool}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %valid.con(f, n, c, fs) : {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, V.Depths()) == Bool.and(_, Nt.Fun.all_valid(rest, fs, V.Depths())) : Bool}
      Nh.all.con(f, n, c, rest, fs, V.Depths())

def all.con(+d: Nt.Fun, +rest: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, h: V.T(Fun.is_valid(d, fs)), g: V.T(Nt.Fun.all_valid(rest, fs, V.Depths()))) ->
  V.T(Nt.Fun.all_valid(Con{d, rest}, fs, V.Depths())):
  %Equal.sym(Bool, Nt.Fun.all_valid(Con{d, rest}, fs, V.Depths()), Bool.and(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths())), all.eq(d, rest, fs)) : V.T(_)
  V.both(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths()), h, g)

def all.app(as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +h: V.T(Nt.Fun.all_valid(as, fs, V.Depths())), g: V.T(Nt.Fun.all_valid(bs, fs, V.Depths()))) ->
  V.T(Nt.Fun.all_valid(List.append(&2, Nt.Fun, as, bs), fs, V.Depths())):
  match as:
    case Nil{}:
      g
    case Con{+d, +rest}:
      +e = {(%all.eq(d, rest, fs) : V.T(_); h) : V.T(Bool.and(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths())))}
      all.con(d, List.append(&2, Nt.Fun, rest, bs), fs, K.and.l(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths()), e),
        all.app(rest, bs, fs, K.and.r(Fun.is_valid(d, fs), Nt.Fun.all_valid(rest, fs, V.Depths()), e), g))

def limit.lt(+n: Nat, few: V.Le(n, 40n)) -> V.T(Nat.is_lt(n, Nt.Fun.limit())):
  truth(Nat.is_lt(n, Nt.Fun.limit()), K.lt.le.lt(n, 41n, Nt.Fun.limit(), K.le.lt(n, 41n, few), {==}))

# a function of the program, which may be in as many calls as the stack holds
def fun.ok(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, few: V.Le(n, 40n), depth: {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}, h: V.Ins.ok(c, n, fs)) ->
  V.T(Fun.is_valid(Nt.Fun{f, n, c}, fs)):
  %valid.con(f, n, c, fs) : V.T(_)
  V.both(Nat.is_lt(n, Nt.Fun.limit()), Nt.Ins.is_valid(c, n, fs, V.Depths(), Nt.Fn.depth(f, V.Depths())), limit.lt(n, few),
    (%Equal.sym(Nat, Nt.Fn.depth(f, V.Depths()), Nt.Call.limit(), depth) : V.T(Nt.Ins.is_valid(c, n, fs, V.Depths(), _)); V.ins.valid(c, n, fs, h)))

# what Select writes before the code c of a function that takes m words for cells
def Head.ins(+m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{m}}},
    Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{m}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}

def head.ins(+m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +few: V.Le(n, 40n), fits: V.T(Nt.Nat.fits(m)),
  h: V.Ins.ok(c, n, fs)) -> V.Ins.ok(Head.ins(m, f, n, c), n, fs):
  +num = {E.fit.some(Nt.Nat.fits(m), Nt.Wd.num{m}, fits) : V.Exp.ok(Nt.Exp.imm{Nt.Wd.num{m}}, n)}
  +es = {[Nt.Exp.imm{Nt.Wd.num{m}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
  ({==}, ({==}, (({==}, ({==}, num)),
    ((E.exps.locs(n, 0n, n, es, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : V.Le(_, n); K.le.refl(n)), (num, ({==}, Unit{}))),
        (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Exp.locs(n, 0n, es)), Nat.add(n, 2n), locs.length(n, 0n, es)) : V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.collect(n)}, _));
         C.is_in(y, st, ps, fs, fe, Nt.Fn.rt{Sl.Rt.collect(n)}, Nat.add(n, 2n), collect.in(n, few, y, st, ps)))), h))))

def of.ok(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +few: V.Le(n, 40n), fits: V.T(Nt.Nat.fits(m)),
  depth: {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}, h: V.Ins.ok(c, n, fs)) -> V.T(Fun.is_valid(Sl.Fun.of(m, f, n, c), fs)):
  match m:
    case 0n:
      %{{==} : {Nt.Fun{f, n, c} == Sl.Fun.of(0n, f, n, c) : Nt.Fun}} : V.T(Fun.is_valid(_, fs))
      fun.ok(f, n, c, fs, few, depth, h)
    case 1n+(+p):
      %{{==} : {Nt.Fun{f, n, Head.ins(1n+p, f, n, c)} == Sl.Fun.of(1n+p, f, n, c) : Nt.Fun}} : V.T(Fun.is_valid(_, fs))
      fun.ok(f, n, Head.ins(1n+p, f, n, c), fs, few, depth, head.ins(1n+p, f, n, c, y, st, ps, fs, fe, few, fits, h))

def gen.ok(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +few: V.Le(n, 40n), fits: V.T(Nt.Nat.fits(Gen.room(g))),
  depth: {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}, h: G.Gen.ok(g, n, fs)) -> V.T(Fun.is_valid(Sl.Gen.fun(g, f, n), fs)):
  match g:
    case Sl.Gen{+c, +m}:
      of.ok(m, f, n, c, y, st, ps, fs, fe, few, fits, depth, h)

# Blocks
# ------

# the values that a block captured
def held.env(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat, +k: Nat, hx: V.Exp.ok(x, k), hl: V.T(Nat.is_lt(l, k))) -> V.Exps.ok(Sl.Held.env(n, x, l, i), k):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (hx, E.exps.loads(p, l, i, k, hl))

# the code c of a block, with the words es, the frame k and n locals
def body.ok(+c: Fl.Code, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +n: Nat, +m: U32, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Code.fits(c, U32.to_nat(m))), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))), +few: V.Le(n, 40n),
  +depth: {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}, he: V.Exps.ok(es, n), hk: V.Exp.ok(k, n)) ->
  V.T(Fun.is_valid(Sl.Gen.fun(Sl.Code.gen(c, Sl.Env.of(es), k, n), f, n), fs)):
  gen.ok(Sl.Code.gen(c, Sl.Env.of(es), k, n), f, n, y, st, ps, fs, fe, few,
    (%Equal.sym(Nat, Gen.room(Sl.Code.gen(c, Sl.Env.of(es), k, n)), Fl.Code.room(c), code.room(c, Sl.Env.of(es), k, n)) : V.T(Nt.Nat.fits(_));
     Fit.fits.le(Fl.Code.room(c), m, Fp.code.room(c, U32.to_nat(m), fits))),
    depth, G.code.gen(c, U32.to_nat(m), Sl.Env.of(es), k, n, y, st, ps, fs, fe, named, fits, jumps, E.env.of(es, n, he), hk))

def words.few(d: Bool) -> V.Le(Sl.Fun.words(d), 40n):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def words.arg(d: Bool, +i: Nat, h: V.T(Nat.is_lt(i, 3n))) -> V.T(Nat.is_lt(i, Sl.Fun.words(d))):
  match d:
    case True{}:
      K.lt.succ(i, 3n, h)
    case False{}:
      h

# m is any bound that fits in 32 bits: with a number here, Bend would count up to it
def block.ok(b: Fl.Block, +m: U32, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Block.fits(b, m)), +jumps: V.T(Fs.Block.jumps(b, Fs.Prog.blocks(Fs.Prog{st, ps}))), +depth: {Nt.Fn.depth(F.Name.of(b), V.Depths()) == Nt.Call.limit() : Nat}) ->
  V.T(Fun.is_valid(Sl.Block.fun(b), fs)):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      +few = {K.and.l(Fl.Way.fits(Fl.Way.run{}, n), Fl.Code.fits(c, U32.to_nat(m)), fits) : V.Le(n, 39n)}
      body.ok(c, f, Sl.Exp.locs(n, 0n, Nil{}), Nt.Exp.loc{n}, 1n+n, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, few, depth,
        E.exps.locs(n, 0n, 1n+n, Nil{}, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : V.Le(_, 1n+n); E.le.up(1n, n)), Unit{}), E.lt.one(n))
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      body.ok(c, f, Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n), Nt.Exp.loc{2n}, Sl.Fun.words(d), m, y, st, ps, fs, fe, named,
        K.and.r(Fl.Way.fits(Fl.Way.fun{d}, n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, words.few(d), depth,
        held.env(n, Nt.Exp.loc{1n}, 0n, 1n, Sl.Fun.words(d), words.arg(d, 1n, {==}), words.arg(d, 0n, {==})), words.arg(d, 2n, {==}))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      body.ok(c, f, Sl.Exp.loads(n, 0n, 1n), Nt.Exp.loc{1n}, 2n, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.exp{}, n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth,
        E.exps.loads(n, 0n, 1n, 2n, {==}), {==})
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      body.ok(c, f, Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, m, y, st, ps, fs, fe, named,
        K.and.r(Fl.Way.fits(Fl.Way.frame{}, n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth, held.env(n, Nt.Exp.loc{0n}, 1n, 2n, 2n, {==}, {==}), {==})
