# flat: plain code never starts a function again
# ==============================================
#
# A jump of plain code goes to the code of a def, to its calls or to the runtime, so to the
# number 0 of a home (few_emit.Far). The blocks with other numbers have no loop for that; those
# of the side tree have none ever (Fn.loops of Emit); and the first block for the calls of a def
# that is no function has one word. So Emit gives plain blocks the code of bare.bend.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Build/proofs/status_code.bend as Sc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ../../../../Compiler/Flat/proofs/few_emit.bend as E
import ../../../../Compiler/Flat/proofs/few_select.bend as S
import ./bare.bend as Ba
import ../../../../Compiler/Flat/proofs/names.bend as Na
import ./weight_load.bend as Wl
import ./weight_spec.bend as prw

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# Blocks without a loop
# ---------------------

def Once(f: Nt.Fun) -> Data:
  match f:
    case Nt.Fun{+g, +n, +c}:
      Not(Em.Fn.loops(g, n) && Em.Ins.again(c, g, n))

def Onces(bs: List<&2, Fl.Block>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Once(Sl.Block.fun(b)), Onces(rest))

def put.of(b: Bool, +f: Nt.Fn, +k: Nat, +n: U32, +c: Nt.Ins, e: Not(b)) -> {Em.Fun.of(b, f, k, n, c) == Em.Fun.body(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c) : Em.Body}:
  match b:
    case True{}:
      K.ft({Em.Fun.of(True{}, f, k, n, c) == Em.Fun.body(Em.Ins.seen(c, n, Em.Seen{0, False{}}), Em.Type.words(k), n, c) : Em.Body}, e)
    case False{}:
      {==}

def put(f: Nt.Fun, h: Once(f)) -> {Em.Fun.put(f) == Ba.put(f) : Em.Body}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      put.of(Em.Fn.loops(g, n) && Em.Ins.again(c, g, n), g, n, U32.from_nat(n), c, h)

def sum(bs: List<&2, Fl.Block>, h: Onces(bs)) -> {Wl.Sum(bs) == Ba.Load(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (i, j) = h
      %put(Sl.Block.fun(b), i) : {Nat.add(Wl.Fun.load(Sl.Block.fun(b)), Wl.Sum(rest)) == Nat.add(7n+Sc.Fun.size(_), Ba.Load(rest)) : Nat}
      %sum(rest, j) : {Nat.add(Wl.Fun.load(Sl.Block.fun(b)), Wl.Sum(rest)) == Nat.add(Wl.Fun.load(Sl.Block.fun(b)), _) : Nat}
      {==}

# FACT: what blocks without a loop take
def load(+bs: List<&2, Fl.Block>, h: Onces(bs)) -> {prw.Blocks.load(bs) == Ba.Load(bs) : Nat}:
  Equal.trans(Nat, prw.Blocks.load(bs), Wl.Sum(bs), Ba.Load(bs), Wl.load(bs), sum(bs, h))

# The side tree
# -------------

def of.once(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, h: Not(Em.Fn.loops(f, n))) -> Once(Sl.Fun.of(m, f, n, c)):
  match m:
    case 0n:
      %Equal.sym(Bool, Em.Fn.loops(f, n), False{}, h) : Not(_ && Em.Ins.again(c, f, n))
      {==}
    case 1n+(+p):
      +d = E.Room(Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c)
      %Equal.sym(Bool, Em.Fn.loops(f, n), False{}, h) : Not(_ && Em.Ins.again(d, f, n))
      {==}

def gen.once(g: Sl.Gen, +f: Nt.Fn, +n: Nat, h: Not(Em.Fn.loops(f, n))) -> Once(Sl.Gen.fun(g, f, n)):
  match g:
    case Sl.Gen{+c, +m}:
      of.once(m, f, n, c, h)

def tree.loops(n: Nat, -k: N.Key(), -u: Nat) -> Not(Em.Fn.loops(Nt.Fn.def{Nt.Side.tree{}, k, u}, n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

def tree.block(+k: N.Key(), +u: Nat, w: Fl.Way, +n: Nat, +c: Fl.Code) -> Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, u}, w, n, c})):
  match w:
    case Fl.Way.run{}:
      gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Nt.Fn.def{Nt.Side.tree{}, k, u}, 1n+n, tree.loops(1n+n, k, u))
    case Fl.Way.fun{+d}:
      gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), Nt.Fn.def{Nt.Side.tree{}, k, u}, Sl.Fun.words(d), tree.loops(Sl.Fun.words(d), k, u))
    case Fl.Way.exp{}:
      gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), Nt.Fn.def{Nt.Side.tree{}, k, u}, 2n, tree.loops(2n, k, u))
    case Fl.Way.frame{}:
      gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), Nt.Fn.def{Nt.Side.tree{}, k, u}, 2n, tree.loops(2n, k, u))

def tree.at(f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, -k: N.Key(), -u: Nat, h: Ok(Nt.Fn.is_eq(f, Nt.Fn.def{Nt.Side.tree{}, k, u}))) -> Once(Sl.Block.fun(Fl.Block{f, w, n, c})):
  match f:
    case Nt.Fn.def{Nt.Side.tree{}, +j, +i}:
      tree.block(j, i, w, n, c)
    case Nt.Fn.def{Nt.Side.call{}, +j, +i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.call{}, j, i}, w, n, c})), h)
    case Nt.Fn.def{Nt.Side.value{}, +j, +i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.value{}, j, i}, w, n, c})), h)
    case Nt.Fn.rt{+i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.rt{i}, w, n, c})), h)

# FACT: blocks of the side tree have no loop
def tree(bs: List<&2, Fl.Block>, +k: N.Key(), +u: Nat, +h: Ok(Fs.Blocks.are_of(bs, Nt.Home.def{Nt.Side.tree{}, k}, u))) -> Onces(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +a = Fl.Block.is_at(Fl.Block{f, w, n, c}, Nt.Fn.def{Nt.Side.tree{}, k, u})
      +b = Fs.Blocks.are_of(rest, Nt.Home.def{Nt.Side.tree{}, k}, 1n+u)
      (tree.at(f, w, n, c, k, u, K.and.l(a, b, h)), tree(rest, k, 1n+u, K.and.r(a, b, h)))

# The calls of a def that is no function
# --------------------------------------

def At(+k: N.Key(), +u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 1n+u}

def and.no(b: Bool) -> Not(b && False{}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def far.eq(f: Nt.Fn, +k: N.Key(), +u: Nat, h: E.Far(f)) -> Not(Nt.Fn.is_eq(At(k, u), f)):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +j, 1n+(+i)}:
      K.ff(Not(Nt.Fn.is_eq(At(k, u), Nt.Fn.def{Nt.Side.call{}, j, 1n+i})), h)
    case Nt.Fn.def{Nt.Side.call{}, +j, 0n}:
      and.no(Sd.Name.is_eq(k, j))
    case Nt.Fn.def{Nt.Side.tree{}, _, _}:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def or.no(a: Bool, b: Bool, h: Not(a), g: Not(b)) -> Not(Bool.or(a, b)):
  match a:
    case True{}:
      K.ft(Not(True{}), h)
    case False{}:
      g

# code with only far jumps does not start such a block again
def again(c: Nt.Ins, +k: N.Key(), +u: Nat, +n: Nat, -xs: N.Keys(), h: E.Ins.only(c, xs)) -> Not(Em.Ins.again(c, At(k, u), n)):
  match c:
    case Nt.Ins.let{_, +d}:
      (_, i) = h
      again(d, k, u, n, xs, i)
    case Nt.Ins.if{_, _, _, +a, +b}:
      (_, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (i, j) = h4
      or.no(Em.Ins.again(a, At(k, u), n), Em.Ins.again(b, At(k, u), n), again(a, k, u, n, xs, i), again(b, k, u, n, xs, j))
    case Nt.Ins.cell{_, _, +d}:
      (_, h2) = h
      (_, i) = h2
      again(d, k, u, n, xs, i)
    case Nt.Ins.call{_, _, +d}:
      (_, i) = h
      again(d, k, u, n, xs, i)
    case Nt.Ins.fix{_, _, _, _, _, _, +d}:
      (_, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (_, i) = h5
      again(d, k, u, n, xs, i)
    case Nt.Ins.jump{+f, +es}:
      (i, _) = h
      +b = Nat.is_eq(n, List.length(&2, Nt.Exp, es))
      %Equal.sym(Bool, Nt.Fn.is_eq(At(k, u), f), False{}, far.eq(f, k, u, i)) : Not(b && _)
      and.no(b)
    case Nt.Ins.goto{_, _}:
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.store{+a, +i, +e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.store{a, i, e, d}, At(k, u), n)), h)
    case Nt.Ins.set{+i, +e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.set{i, e, d}, At(k, u), n)), h)
    case Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.put{a, x, e, d}, At(k, u), n)), h)
    case Nt.Ins.grow{+e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.grow{e, d}, At(k, u), n)), h)
    case Nt.Ins.flat_grow{+e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.flat_grow{e, d}, At(k, u), n)), h)
    case Nt.Ins.flat_set{+a, +e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.flat_set{a, e, d}, At(k, u), n)), h)
    case Nt.Ins.flat_get{+e, +d}:
      K.ff(Not(Em.Ins.again(Nt.Ins.flat_get{e, d}, At(k, u), n)), h)

# the block after the first one: with xs, the labels that its code may name
def far.of(m: Nat, +k: N.Key(), +u: Nat, +n: Nat, +c: Nt.Ins, -xs: N.Keys(), h: E.Ins.only(c, xs)) -> Once(Sl.Fun.of(m, At(k, u), n, c)):
  match m:
    case 0n:
      %Equal.sym(Bool, Em.Ins.again(c, At(k, u), n), False{}, again(c, k, u, n, xs, h)) : Not(Em.Fn.loops(At(k, u), n) && _)
      and.no(Em.Fn.loops(At(k, u), n))
    case 1n+(+p):
      +a = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, At(k, u)}}])} : Nt.Ins}
      +e = and.no(Nat.is_eq(n, List.length(&2, Nt.Exp, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, At(k, u)}}]))))
      %Equal.sym(Bool, Bool.or(Em.Ins.again(a, At(k, u), n), Em.Ins.again(c, At(k, u), n)), False{}, or.no(Em.Ins.again(a, At(k, u), n), Em.Ins.again(c, At(k, u), n), e, again(c, k, u, n, xs, h))) : Not(Em.Fn.loops(At(k, u), n) && _)
      and.no(Em.Fn.loops(At(k, u), n))

def far.gen(g: Sl.Gen, +k: N.Key(), +u: Nat, +n: Nat, -xs: N.Keys(), h: S.Gen.only(g, xs)) -> Once(Sl.Gen.fun(g, At(k, u), n)):
  match g:
    case Sl.Gen{+c, +m}:
      far.of(m, k, u, n, c, xs, h)

def far.block(+k: N.Key(), +u: Nat, w: Fl.Way, +n: Nat, +c: Fl.Code, +xs: N.Keys(), h: S.Code.only(c, xs)) -> Once(Sl.Block.fun(Fl.Block{At(k, u), w, n, c})):
  match w:
    case Fl.Way.run{}:
      +es = Sl.Exp.locs(n, 0n, Nil{})
      far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), k, u, 1n+n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, S.env.of(es, xs, S.locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, h))
    case Fl.Way.fun{+d}:
      +es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)
      +m = Sl.Fun.words(d)
      far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), k, u, m, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, h))
    case Fl.Way.exp{}:
      +es = Sl.Exp.loads(n, 0n, 1n)
      far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), k, u, 2n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, S.env.of(es, xs, S.loads(n, 0n, 1n, xs)), Unit{}, h))
    case Fl.Way.frame{}:
      +es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)
      +e = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}
      far.gen(Sl.Code.gen(c, Sl.Env.of(es), e, 2n), k, u, 2n, xs, S.code(c, Sl.Env.of(es), e, 2n, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, h))

def far.zero(a: Bool, b: Bool, h: Ok(a && b && False{})) -> Ok(False{}):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      h
    case False{} _:
      h

def far.at(f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +k: N.Key(), +u: Nat, +xs: N.Keys(), h: Ok(Nt.Fn.is_eq(f, At(k, u))), g: S.Code.only(c, xs)) -> Once(Sl.Block.fun(Fl.Block{f, w, n, c})):
  match f:
    case Nt.Fn.def{Nt.Side.call{}, +j, 1n+(+i)}:
      far.block(j, i, w, n, c, xs, g)
    case Nt.Fn.def{Nt.Side.call{}, +j, 0n}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.call{}, j, 0n}, w, n, c})), far.zero(True{}, Sd.Name.is_eq(j, k), h))
    case Nt.Fn.def{Nt.Side.tree{}, +j, +i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, j, i}, w, n, c})), h)
    case Nt.Fn.def{Nt.Side.value{}, +j, +i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.value{}, j, i}, w, n, c})), h)
    case Nt.Fn.rt{+i}:
      K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.rt{i}, w, n, c})), h)

def far(bs: List<&2, Fl.Block>, +k: N.Key(), +u: Nat, +xs: N.Keys(), +h: Ok(Fs.Blocks.are_of(bs, Nt.Home.def{Nt.Side.call{}, k}, 1n+u)), g: S.Blocks.only(bs, xs)) -> Onces(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = g
      +a = Fl.Block.is_at(Fl.Block{f, w, n, c}, At(k, u))
      +b = Fs.Blocks.are_of(rest, Nt.Home.def{Nt.Side.call{}, k}, 2n+u)
      (far.at(f, w, n, c, k, u, xs, K.and.l(a, b, h), i), far(rest, k, 1n+u, xs, K.and.r(a, b, h), j))

def run.of(r: Fa.Flat, +k: N.Key(), +xs: N.Keys(), h: Ok(Fs.Blocks.are_of(Fa.Flat.blocks(r, Nt.Fn.call(k), 0n, Nil{}), Nt.Home.def{Nt.Side.call{}, k}, 0n)), g: S.Blocks.only(Fa.Flat.blocks(r, Nt.Fn.call(k), 0n, Nil{}), xs)) -> Onces(Fa.Flat.blocks(r, Nt.Fn.call(k), 0n, Nil{})):
  match r:
    case Fa.Flat{+c, +bs, _}:
      (_, j) = g
      (gen.once(Sl.Code.gen(c, Sl.Env.of(Nil{}), Nt.Exp.loc{0n}, 1n), Nt.Fn.call(k), 1n, {==}),
        far(Fa.Blocks.rev(bs, Nil{}), k, 0n, xs, K.and.r(Fl.Block.is_at(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, c}, Nt.Fn.call(k)), Fs.Blocks.are_of(Fa.Blocks.rev(bs, Nil{}), Nt.Home.def{Nt.Side.call{}, k}, 1n), h), j))

# FACT: the blocks for the calls of a def that is no function have no loop
def run(+ns: Nm.Trie<Fc.Info>, +k: N.Key(), +c: Cd.Code, +xs: N.Keys(), g: S.Blocks.only(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}), xs)) -> Onces(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c})):
  run.of(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), k, xs, Na.side.is(Nt.Side.call{}, ns, Nil{}, Cd.Def.run{k, c}), g)
