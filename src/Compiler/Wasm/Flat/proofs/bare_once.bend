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
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Face/impl.bend as Fc
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Build/proofs/status_code.bend as Sc
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/few_names.bend as N
import ../../../Flat/proofs/few_emit.bend as E
import ../../../Flat/proofs/few_select.bend as S
import ./bare.bend as Ba
import ../../../Flat/proofs/names.bend as Na
import ./weight_load.bend as Wl
import ./weight_spec.bend as prw
import ../../../../Shared/proofs/split.bend as By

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

def sum(bs: List<&2, Fl.Block>, h: Onces(bs)) -> {Wl.Sum(bs) == Ba.Load(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (i, j) = h
      %{\{Nt.Fun: +g => +n => +c => h2 => By.bool(Em.Fn.loops(g, n) && Em.Ins.again(c, g, n), b2 => @e: Not(b2) -> {Em.Fun.of(b2, g, n, U32.from_nat(n), c) == Em.Fun.body(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), Em.Type.words(n), U32.from_nat(n), c) : Em.Body}, e => K.ft({Em.Fun.of(True{}, g, n, U32.from_nat(n), c) == Em.Fun.body(Em.Ins.seen(c, U32.from_nat(n), Em.Seen{0, False{}}), Em.Type.words(n), U32.from_nat(n), c) : Em.Body}, e), e => {==})(h2); \{}} : @f2: Nt.Fun -> @h2: Once(f2) -> {Em.Fun.put(f2) == Ba.put(f2) : Em.Body}}(Sl.Block.fun(b), i) : {Nat.add(Wl.Fun.load(Sl.Block.fun(b)), Wl.Sum(rest)) == Nat.add(7n+Sc.Fun.size(_), Ba.Load(rest)) : Nat}
      %sum(rest, j) : {Nat.add(Wl.Fun.load(Sl.Block.fun(b)), Wl.Sum(rest)) == Nat.add(Wl.Fun.load(Sl.Block.fun(b)), _) : Nat}
      {==}

# FACT: what blocks without a loop take
def load(+bs: List<&2, Fl.Block>, h: Onces(bs)) -> {prw.Blocks.load(bs) == Ba.Load(bs) : Nat}:
  Equal.trans(Nat, prw.Blocks.load(bs), Wl.Sum(bs), Ba.Load(bs), Wl.load(bs), sum(bs, h))

def gen.once(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +h: Not(Em.Fn.loops(f, n))) -> Once(Sl.Gen.fun(g, f, n)):
  match g:
    case Sl.Gen{+c, +m}:
      By.nat(m, m2 => Once(Sl.Fun.of(m2, f, n, c)), (%Equal.sym(Bool, Em.Fn.loops(f, n), False{}, h) : Not(_ && Em.Ins.again(c, f, n)); {==}), +p => (+d = E.Room(Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c); %Equal.sym(Bool, Em.Fn.loops(f, n), False{}, h) : Not(_ && Em.Ins.again(d, f, n)); {==}))

def tree.loops(n: Nat, -k: N.Key(), -u: Nat) -> Not(Em.Fn.loops(Nt.Fn.def{Nt.Side.tree{}, k, u}, n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

# FACT: blocks of the side tree have no loop
def tree(bs: List<&2, Fl.Block>, +k: N.Key(), +u: Nat, +h: Ok(Fs.Blocks.are_of(bs, Nt.Home.def{Nt.Side.tree{}, k}, u))) -> Onces(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +a = Fl.Block.is_at(Fl.Block{f, w, n, c}, Nt.Fn.def{Nt.Side.tree{}, k, u})
      +b = Fs.Blocks.are_of(rest, Nt.Home.def{Nt.Side.tree{}, k}, 1n+u)
      ({\{Nt.Fn.def: \{Nt.Side.tree: +j => +i => \{Fl.Way.run: h2 => gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), Nt.Fn.def{Nt.Side.tree{}, j, i}, 1n+n, tree.loops(1n+n, j, i)); \{Fl.Way.fun: +d => h2 => gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), Nt.Fn.def{Nt.Side.tree{}, j, i}, Sl.Fun.words(d), tree.loops(Sl.Fun.words(d), j, i)); \{Fl.Way.exp: h2 => gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), Nt.Fn.def{Nt.Side.tree{}, j, i}, 2n, tree.loops(2n, j, i)); \{Fl.Way.frame: h2 => gen.once(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), Nt.Fn.def{Nt.Side.tree{}, j, i}, 2n, tree.loops(2n, j, i)); \{}}}}}; \{Nt.Side.call: +w980 => +w981 => +w2 => h2 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.call{}, w980, w981}, w2, n, c})), h2); \{Nt.Side.value: +w982 => +w983 => +w2 => h2 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.value{}, w982, w983}, w2, n, c})), h2); \{}}}}; \{Nt.Fn.rt: +w984 => +w2 => h2 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.rt{w984}, w2, n, c})), h2); \{}}} : @f2: Nt.Fn -> @+w2: Fl.Way -> @h2: Ok(Nt.Fn.is_eq(f2, Nt.Fn.def{Nt.Side.tree{}, k, u})) -> Once(Sl.Block.fun(Fl.Block{f2, w2, n, c}))}(f, w, K.and.l(a, b, h)), tree(rest, k, 1n+u, K.and.r(a, b, h)))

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

def or.no(a: Bool, b: Bool, h: Not(a), g: Not(b)) -> Not(Bool.or(a, b)):
  match a:
    case True{}:
      K.ft(Not(a), h)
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
      %Equal.sym(Bool, Nt.Fn.is_eq(At(k, u), f), False{}, {\{Nt.Fn.def: \{Nt.Side.call: +j2 => \{Succ: +i2 => h6 => K.ff(Not(Nt.Fn.is_eq(At(k, u), Nt.Fn.def{Nt.Side.call{}, j2, 1n+i2})), h6); \{Zero: h6 => and.no(Sd.Name.is_eq(k, j2)); \{}}}; \{Nt.Side.tree: _ => _ => h6 => {==}; \{Nt.Side.value: _ => _ => h6 => {==}; \{}}}}; \{Nt.Fn.rt: _ => h6 => {==}; \{}}} : @f2: Nt.Fn -> @h6: E.Far(f2) -> Not(Nt.Fn.is_eq(At(k, u), f2))}(f, i)) : Not(b && _)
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
    case Nt.Ins.put{_, _, _, _}:
      K.ff(Not(Em.Ins.again(c, At(k, u), n)), h)
    case Nt.Ins.grow{_, _}:
      K.ff(Not(Em.Ins.again(c, At(k, u), n)), h)
    case Nt.Ins.flat_grow{_, _}:
      K.ff(Not(Em.Ins.again(c, At(k, u), n)), h)
    case Nt.Ins.flat_set{_, _, _}:
      K.ff(Not(Em.Ins.again(c, At(k, u), n)), h)
    case Nt.Ins.flat_get{_, _}:
      K.ff(Not(Em.Ins.again(c, At(k, u), n)), h)

def far.gen(g: Sl.Gen, +k: N.Key(), +u: Nat, +n: Nat, -xs: N.Keys(), +h: S.Gen.only(g, xs)) -> Once(Sl.Gen.fun(g, At(k, u), n)):
  match g:
    case Sl.Gen{+c, +m}:
      By.nat(m, m2 => Once(Sl.Fun.of(m2, At(k, u), n, c)), (%Equal.sym(Bool, Em.Ins.again(c, At(k, u), n), False{}, again(c, k, u, n, xs, h)) : Not(Em.Fn.loops(At(k, u), n) && _); and.no(Em.Fn.loops(At(k, u), n))), +p => (+a = {Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, At(k, u)}}])} : Nt.Ins}; +e = and.no(Nat.is_eq(n, List.length(&2, Nt.Exp, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, At(k, u)}}])))); %Equal.sym(Bool, Bool.or(Em.Ins.again(a, At(k, u), n), Em.Ins.again(c, At(k, u), n)), False{}, or.no(Em.Ins.again(a, At(k, u), n), Em.Ins.again(c, At(k, u), n), e, again(c, k, u, n, xs, h))) : Not(Em.Fn.loops(At(k, u), n) && _); and.no(Em.Fn.loops(At(k, u), n))))

def far(bs: List<&2, Fl.Block>, +k: N.Key(), +u: Nat, +xs: N.Keys(), +h: Ok(Fs.Blocks.are_of(bs, Nt.Home.def{Nt.Side.call{}, k}, 1n+u)), g: S.Blocks.only(bs, xs)) -> Onces(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = g
      +a = Fl.Block.is_at(Fl.Block{f, w, n, c}, At(k, u))
      +b = Fs.Blocks.are_of(rest, Nt.Home.def{Nt.Side.call{}, k}, 2n+u)
      ({\{Nt.Fn.def: \{Nt.Side.call: +j2 => \{Succ: +i2 => \{Fl.Way.run: h3 => (+es = Sl.Exp.locs(n, 0n, Nil{}); far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), j2, i2, 1n+n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, S.env.of(es, xs, S.locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, i))); \{Fl.Way.fun: +d => h3 => (+es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n); +m = Sl.Fun.words(d); far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), j2, i2, m, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, i))); \{Fl.Way.exp: h3 => (+es = Sl.Exp.loads(n, 0n, 1n); far.gen(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), j2, i2, 2n, xs, S.code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, S.env.of(es, xs, S.loads(n, 0n, 1n, xs)), Unit{}, i))); \{Fl.Way.frame: h3 => (+es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n); +e = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}; far.gen(Sl.Code.gen(c, Sl.Env.of(es), e, 2n), j2, i2, 2n, xs, S.code(c, Sl.Env.of(es), e, 2n, xs, S.env.of(es, xs, S.held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, i))); \{}}}}}; \{Zero: +w2 => h3 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.call{}, j2, 0n}, w2, n, c})), {\{True: \{True: h2 => h2; \{False: h2 => h2; \{}}}; \{False: _ => h2 => h2; \{}}} : @a2: Bool -> @b2: Bool -> @h2: Ok(a2 && b2 && False{}) -> Ok(False{})}(True{}, Sd.Name.is_eq(j2, k), h3)); \{}}}; \{Nt.Side.tree: +w985 => +w986 => +w2 => h3 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, w985, w986}, w2, n, c})), h3); \{Nt.Side.value: +w987 => +w988 => +w2 => h3 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.value{}, w987, w988}, w2, n, c})), h3); \{}}}}; \{Nt.Fn.rt: +w989 => +w2 => h3 => K.ff(Once(Sl.Block.fun(Fl.Block{Nt.Fn.rt{w989}, w2, n, c})), h3); \{}}} : @f2: Nt.Fn -> @+w2: Fl.Way -> @h3: Ok(Nt.Fn.is_eq(f2, At(k, u))) -> Once(Sl.Block.fun(Fl.Block{f2, w2, n, c}))}(f, w, K.and.l(a, b, h)), far(rest, k, 1n+u, xs, K.and.r(a, b, h), j))

# FACT: the blocks for the calls of a def that is no function have no loop
def run(+ns: Nm.Trie<Fc.Info>, +k: N.Key(), +c: Cd.Code, +xs: N.Keys(), g: S.Blocks.only(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c}), xs)) -> Onces(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, c})):
  {\{Fa.Flat: +c2 => +bs => _ => h2 => \{Tuple: _ => j => (gen.once(Sl.Code.gen(c2, Sl.Env.of(Nil{}), Nt.Exp.loc{0n}, 1n), Nt.Fn.call(k), 1n, {==}), far(Fa.Blocks.rev(bs, Nil{}), k, 0n, xs, K.and.r(Fl.Block.is_at(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, c2}, Nt.Fn.call(k)), Fs.Blocks.are_of(Fa.Blocks.rev(bs, Nil{}), Nt.Home.def{Nt.Side.call{}, k}, 1n), h2), j)); \{}}; \{}} : @r2: Fa.Flat -> @h2: Ok(Fs.Blocks.are_of(Fa.Flat.blocks(r2, Nt.Fn.call(k), 0n, Nil{}), Nt.Home.def{Nt.Side.call{}, k}, 0n)) -> @g2: S.Blocks.only(Fa.Flat.blocks(r2, Nt.Fn.call(k), 0n, Nil{}), xs) -> Onces(Fa.Flat.blocks(r2, Nt.Fn.call(k), 0n, Nil{}))}(Fa.Code.flat(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), 0n, Nil{}, 1n), Na.side.is(Nt.Side.call{}, ns, Nil{}, Cd.Def.run{k, c}), g)
