# selection: where the functions of a program are
# ===============================================
#
# The function of each block is in the program, under the name of the block.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Sp
import ../../../Shared/proofs/split.bend as By
import ../../Drive/proofs/terms.bend as Te
import ../../Wasm/Flat/proofs/terms.bend as Te2
import ./terms.bend as Te3


# Names
# -----

def side.eq(s: Nt.Side, t: Nt.Side, h: K.Yes(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({s == t : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({s == t : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({s == t : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({s == t : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({s == t : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({s == t : Nt.Side}, h)

def fn.eq(f: Nt.Fn, g: Nt.Fn, h: K.Yes(Nt.Fn.is_eq(f, g))) -> {f == g : Nt.Fn}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +j, +u}:
      +t2 = Sd.Name.is_eq(k, j)
      +t1 = Nt.Side.is_eq(s, t)
      +c = {h : K.Yes(t1 && t2 && Nat.is_eq(i, u))}
      +d = K.and.l(t1 && t2, Nat.is_eq(i, u), c)
      %side.eq(s, t, K.and.l(t1, t2, d)) : {f == Nt.Fn.def{_, j, u} : Nt.Fn}
      %Nm.name.eq(k, j, K.and.r(t1, t2, d)) : {f == Nt.Fn.def{s, _, u} : Nt.Fn}
      %K.eq.nat(i, u, K.and.r(t1 && t2, Nat.is_eq(i, u), c)) : {f == Nt.Fn.def{s, k, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j}:
      Equal.cong(Nat, Nt.Fn, n => Nt.Fn.rt{n}, i, j, K.eq.nat(i, j, h))
    case Nt.Fn.def{_, _, _} Nt.Fn.rt{_}:
      K.ff({f == g : Nt.Fn}, h)
    case Nt.Fn.rt{_} Nt.Fn.def{_, _, _}:
      K.ff({f == g : Nt.Fn}, h)

# Lists of functions and of blocks
# --------------------------------

def Prog.whole(r: List<&2, Nt.Fun>, st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, Sl.Blocks.sel(st)), Raw.funs.sel(ps))

# the functions of the program that starts with the blocks st and has the parts ps, for
# any layout y of the memory
def Prog.funs(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  Prog.whole(Rt.Runtime.funs.of(y), st, ps)

# the blocks that the program does not have from the runtime
def Prog.own(st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> List<&2, Fl.Block>:
  Te3.append.of2(st, ps)

def fun.app(as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +f: Nt.Fn) ->
  {Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f) == Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)) : Maybe<&2, Nt.Fun>}:
  match as:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      By.bool(Nt.Fun.is_at(d, f), hit => {Nt.Fun.find.if(hit, d, _ => Nt.Fun.find(List.append(&2, Nt.Fun, rest, bs), f)) == Maybe.or(&2, Nt.Fun, Nt.Fun.find.if(hit, d, _ => Nt.Fun.find(rest, f)), Nt.Fun.find(bs, f)) : Maybe<&2, Nt.Fun>}, {==}, fun.app(rest, bs, f))

def block.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn) ->
  {Fl.Block.find(Te.append.of2(as, bs), f) == Maybe.or(&2, Fl.Block, Fl.Block.find(as, f), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      By.bool(Fl.Block.is_at(d, f), hit => {Fl.Block.find.if(hit, d, _ => Fl.Block.find(Te.append.of2(rest, bs), f)) == Maybe.or(&2, Fl.Block, Fl.Block.find.if(hit, d, _ => Fl.Block.find(rest, f)), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}, {==}, block.app(rest, bs, f))

def gen.at(e: Sl.Gen, +f: Nt.Fn, +n: Nat, +g: Nt.Fn) -> {Nt.Fun.is_at(Sl.Gen.fun(e, f, n), g) == Nt.Fn.is_eq(f, g) : Bool}:
  match e:
    case Sl.Gen{+c, +m}:
      By.nat(m, m2 => {Nt.Fun.is_at(Sl.Fun.of(m2, f, n, c), g) == Nt.Fn.is_eq(f, g) : Bool}, {==}, _ => {==})

def block.at(b: Fl.Block, +g: Nt.Fn) -> {Nt.Fun.is_at(Sl.Block.fun(b), g) == Fl.Block.is_at(b, g) : Bool}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Te3.of.locs(n), Nt.Exp.loc{n}, 1n+n), f, 1n+n, g)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.at(Sl.Code.gen(c, Te3.of.env(n), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), g)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, g)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Te3.of.loc(n), Te2.load.loc(), 2n), f, 2n, g)

# The names of the program's own blocks
# -------------------------------------

# f is no function of the runtime
def Fn.is_own(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{u}:
      Nat.is_le(127n, u)

def own.next(h: Nt.Home, +u: Nat, l: K.Yes(Fn.is_own(Nt.Home.fn(h, u)))) -> K.Yes(Fn.is_own(Nt.Home.fn(h, 1n+u))):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.le.succ(127n, u, l)

def Name.of(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{f, _, _, _}:
      f

def at.name(b: Fl.Block, +f: Nt.Fn, h: K.Yes(Fl.Block.is_at(b, f))) -> {Name.of(b) == f : Nt.Fn}:
  match b:
    case Fl.Block{+g, _, _, _}:
      fn.eq(g, f, h)

def own.of(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +n: K.Yes(Fs.Blocks.are_of(bs, h, u)), +l: K.Yes(Fn.is_own(Nt.Home.fn(h, u))),
  g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> K.Yes(Fn.is_own(f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, K.Yes(Fn.is_own(f)), x, g)
    case Con{+b, +rest}:
      By.bool.of(Fl.Block.is_at(b, f), hit => @g2: {Fl.Block.find.if(hit, b, _ => Fl.Block.find(rest, f)) == Some{x} : Maybe<&2, Fl.Block>} -> K.Yes(Fn.is_own(f)), +e2 => g2 => (%at.name(b, f, e2) : K.Yes(Fn.is_own(_)); (%Equal.sym(Nt.Fn, Name.of(b), Nt.Home.fn(h, u), at.name(b, Nt.Home.fn(h, u), K.and.l(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n))) : K.Yes(Fn.is_own(_)); l)), e2 => g2 => own.of(rest, h, 1n+u, f, x, K.and.r(Te.is_at.fn(b, h, u), Fs.Blocks.are_of(rest, h, 1n+u), n), own.next(h, u, l), g2))(g)

def home.own(h: Nt.Home, e: K.Yes(Te3.not.rt(h))) -> K.Yes(Fn.is_own(Nt.Home.fn(h, 0n))):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      e

# the first list that has the block
def own.or(m: Maybe<&2, Fl.Block>, +z: Maybe<&2, Fl.Block>, -f: Nt.Fn, +x: Fl.Block, g: {Maybe.or(&2, Fl.Block, m, z) == Some{x} : Maybe<&2, Fl.Block>},
  a: {m == Some{x} : Maybe<&2, Fl.Block>} -> K.Yes(Fn.is_own(f)), b: {z == Some{x} : Maybe<&2, Fl.Block>} -> K.Yes(Fn.is_own(f))) -> K.Yes(Fn.is_own(f)):
  match m:
    case Some{_}:
      a(g)
    case None{}:
      b(g)

def own.parts(ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +n: K.Yes(Fs.Parts.are_named(ps)), g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> K.Yes(Fn.is_own(f)):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, K.Yes(Fn.is_own(f)), x, g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t3 = Fs.Blocks.are_of(bs, h, 0n)
      +t1 = Te3.not.rt(h) && Te3.not.of2(rest, h)
      +t2 = t1 && t3
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      own.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f), f, x,
        (%block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
        e => own.of(bs, h, 0n, f, x, K.and.r(t1, t3, n2),
          home.own(h, K.and.l(Te3.not.rt(h), Te3.not.of2(rest, h), K.and.l(t1, t3, n2))), e),
        e => own.parts(rest, f, x, K.and.r(t2, Fs.Parts.are_named(rest), n), e))

# the names of p are those of its places
def Named(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  K.P2(K.Yes(Te3.are_of.rt(st)), K.Yes(Fs.Parts.are_named(ps)))

def own.found(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +x: Fl.Block, g: {Fl.Block.find(Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> K.Yes(Fn.is_own(f)):
  (n, m) = named
  own.or(Fl.Block.find(st, f), Fl.Block.find(Fs.Parts.blocks(ps), f), f, x, (%block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
    e => own.of(st, Nt.Home.rt{}, Fs.Prog.start(), f, x, n, {==}, e), e => own.parts(ps, f, x, m, e))

# The blocks of the runtime
# -------------------------

# those that every program has
def Prog.rt() -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), [Fl.Rt.thunk()]))

def prog.blocks(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Fs.Prog.blocks(Fs.Prog{st, ps}) == List.append(&2, Fl.Block, Prog.rt(), Prog.own(st, ps)) : List<&2, Fl.Block>}:
  {==}

# fs has the function of each block of bs
def All.in(bs: List<&2, Fl.Block>, +fs: List<&2, Nt.Fun>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2({Nt.Fun.find(fs, Name.of(b)) == Some{Sl.Block.fun(b)} : Maybe<&2, Nt.Fun>}, All.in(rest, fs))

def in.find(bs: List<&2, Fl.Block>, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +x: Fl.Block, all: All.in(bs, fs), g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}, x, g)
    case Con{+b, +rest}:
      (a, c) = all
      By.bool.of(Fl.Block.is_at(b, f), hit => @g2: {Fl.Block.find.if(hit, b, _ => Fl.Block.find(rest, f)) == Some{x} : Maybe<&2, Fl.Block>} -> {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}, e2 => g2 => (%at.name(b, f, e2) : {Nt.Fun.find(fs, _) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}; %K.some.inj(Fl.Block, b, x, g2) : {Nt.Fun.find(fs, Name.of(b)) == Some{Sl.Block.fun(_)} : Maybe<&2, Nt.Fun>}; a), e2 => g2 => in.find(rest, fs, f, x, c, g2))(g)

def rt.none(f: Nt.Fn, +y: Rt.Layout, h: K.Yes(Fn.is_own(f))) -> {Nt.Fun.find(Rt.Runtime.funs.of(y), f) == None{} : Maybe<&2, Nt.Fun>}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(127n, u, h) : {Nt.Fun.find(Rt.Runtime.funs.of(y), Nt.Fn.rt{_}) == None{} : Maybe<&2, Nt.Fun>}
      {==}

# a jump to a block of the program finds a function that takes its words
def fun.takes(b: Bool, c: Nt.Ins, h: K.Yes(b)) -> K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(b, c))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def gen.takes(e: Sl.Gen, +f: Nt.Fn, +n: Nat, +k: Nat, +h: K.Yes(Nat.is_eq(n, k))) -> K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Gen.fun(e, f, n)}, k))):
  match e:
    case Sl.Gen{+c, +m}:
      By.nat(m, m2 => K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.of(m2, f, n, c)}, k))), fun.takes(Nat.is_eq(n, k), c, h), +p => fun.takes(Nat.is_eq(n, k), Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}}, Te2.jump.rt(n, p, f), c}, h))

def block.takes(b: Fl.Block, +m: Nat, h: K.Yes(Fs.Block.takes(Some{b}, m))) -> K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(b)}, 1n+m))):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.takes(Sl.Code.gen(c, Te3.of.locs(n), Nt.Exp.loc{n}, 1n+n), f, 1n+n, 1n+m, h)
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      K.ff(K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(b)}, 1n+m))), h)
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      K.ff(K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(b)}, 1n+m))), h)
    case Fl.Block{_, Fl.Way.frame{}, _, _}:
      K.ff(K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(b)}, 1n+m))), h)
