# selection: where the functions of a program are
# ===============================================
#
# The function of each block is in the program, under the name of the block.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Sp

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Names
# -----

def side.eq(s: Nt.Side, t: Nt.Side, h: T(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)

def fn.eq(f: Nt.Fn, g: Nt.Fn, h: T(Nt.Fn.is_eq(f, g))) -> {f == g : Nt.Fn}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +j, +u}:
      +c = {h : T(Nt.Side.is_eq(s, t) && Sd.Name.is_eq(k, j) && Nat.is_eq(i, u))}
      +d = K.and.l(Nt.Side.is_eq(s, t) && Sd.Name.is_eq(k, j), Nat.is_eq(i, u), c)
      %side.eq(s, t, K.and.l(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{_, j, u} : Nt.Fn}
      %Nm.name.eq(k, j, K.and.r(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), d)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{s, _, u} : Nt.Fn}
      %K.eq.nat(i, u, K.and.r(Nt.Side.is_eq(s, t) && Sd.Name.is_eq(k, j), Nat.is_eq(i, u), c)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{s, k, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j}:
      Equal.cong(Nat, Nt.Fn, n => Nt.Fn.rt{n}, i, j, K.eq.nat(i, j, h))
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.rt{+j}:
      K.ff({Nt.Fn.def{s, k, i} == Nt.Fn.rt{j} : Nt.Fn}, h)
    case Nt.Fn.rt{+j} Nt.Fn.def{+s, +k, +i}:
      K.ff({Nt.Fn.rt{j} == Nt.Fn.def{s, k, i} : Nt.Fn}, h)

# Lists of functions and of blocks
# --------------------------------

def funs.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>) ->
  {Sl.Blocks.funs(List.append(&2, Fl.Block, as, bs)) == List.append(&2, Nt.Fun, Sl.Blocks.funs(as), Sl.Blocks.funs(bs)) : List<&2, Nt.Fun>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, l => Con{Sl.Block.fun(a), l}, Sl.Blocks.funs(List.append(&2, Fl.Block, rest, bs)),
        List.append(&2, Nt.Fun, Sl.Blocks.funs(rest), Sl.Blocks.funs(bs)), funs.app(rest, bs))

def native.funs(ps: List<&2, Fs.Part>) -> {Nt.Parts.funs(Sp.Parts.native(ps)) == Sl.Blocks.funs(Fs.Parts.blocks(ps)) : List<&2, Nt.Fun>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{_, +bs}, +rest}:
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.funs(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest))),
        List.append(&2, Nt.Fun, Sl.Blocks.funs(bs), Sl.Blocks.funs(Fs.Parts.blocks(rest))), funs.app(bs, Fs.Parts.blocks(rest))) :
        {List.append(&2, Nt.Fun, Sl.Blocks.funs(bs), Nt.Parts.funs(Sp.Parts.native(rest))) == _ : List<&2, Nt.Fun>}
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, l => List.append(&2, Nt.Fun, Sl.Blocks.funs(bs), l), Nt.Parts.funs(Sp.Parts.native(rest)),
        Sl.Blocks.funs(Fs.Parts.blocks(rest)), native.funs(rest))

# the functions of the program that starts with the blocks st and has the parts ps, for
# any layout y of the memory
def Prog.funs(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(st)), Nt.Parts.funs(Sp.Parts.native(ps)))

# the blocks that the program does not have from the runtime
def Prog.own(st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>) -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))

def prog.funs(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) ->
  {Prog.funs(y, st, ps) == List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(Prog.own(st, ps))) : List<&2, Nt.Fun>}:
  %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.funs(Prog.own(st, ps)), List.append(&2, Nt.Fun, Sl.Blocks.funs(st), Sl.Blocks.funs(Fs.Parts.blocks(ps))), funs.app(st, Fs.Parts.blocks(ps))) :
    {Prog.funs(y, st, ps) == List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), _) : List<&2, Nt.Fun>}
  %native.funs(ps) : {Prog.funs(y, st, ps) == List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), List.append(&2, Nt.Fun, Sl.Blocks.funs(st), _)) : List<&2, Nt.Fun>}
  K.app.assoc(Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.funs(st), Nt.Parts.funs(Sp.Parts.native(ps)))

# Finding
# -------

def fun.app.if(hit: Bool, +d: Nt.Fun, +x: Maybe<&2, Nt.Fun>, +z: Maybe<&2, Nt.Fun>, +w: Maybe<&2, Nt.Fun>, e: {w == Maybe.or(&2, Nt.Fun, x, z) : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find.if(hit, d, _ => w) == Maybe.or(&2, Nt.Fun, Nt.Fun.find.if(hit, d, _ => x), z) : Maybe<&2, Nt.Fun>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def fun.app(as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +f: Nt.Fn) ->
  {Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f) == Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)) : Maybe<&2, Nt.Fun>}:
  match as:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      fun.app.if(Nt.Fun.is_at(d, f), d, Nt.Fun.find(rest, f), Nt.Fun.find(bs, f), Nt.Fun.find(List.append(&2, Nt.Fun, rest, bs), f), fun.app(rest, bs, f))

def block.app.if(hit: Bool, +d: Fl.Block, +x: Maybe<&2, Fl.Block>, +z: Maybe<&2, Fl.Block>, +w: Maybe<&2, Fl.Block>, e: {w == Maybe.or(&2, Fl.Block, x, z) : Maybe<&2, Fl.Block>}) ->
  {Fl.Block.find.if(hit, d, _ => w) == Maybe.or(&2, Fl.Block, Fl.Block.find.if(hit, d, _ => x), z) : Maybe<&2, Fl.Block>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def block.app(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn) ->
  {Fl.Block.find(List.append(&2, Fl.Block, as, bs), f) == Maybe.or(&2, Fl.Block, Fl.Block.find(as, f), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      block.app.if(Fl.Block.is_at(d, f), d, Fl.Block.find(rest, f), Fl.Block.find(bs, f), Fl.Block.find(List.append(&2, Fl.Block, rest, bs), f), block.app(rest, bs, f))

# the function of a block has the name of the block
def of.at(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +g: Nt.Fn) -> {Nt.Fun.is_at(Sl.Fun.of(m, f, n, c), g) == Nt.Fn.is_eq(f, g) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def gen.at(e: Sl.Gen, +f: Nt.Fn, +n: Nat, +g: Nt.Fn) -> {Nt.Fun.is_at(Sl.Gen.fun(e, f, n), g) == Nt.Fn.is_eq(f, g) : Bool}:
  match e:
    case Sl.Gen{+c, +m}:
      of.at(m, f, n, c, g)

def block.at(b: Fl.Block, +g: Nt.Fn) -> {Nt.Fun.is_at(Sl.Block.fun(b), g) == Fl.Block.is_at(b, g) : Bool}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n, g)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.at(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), g)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, g)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.at(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, g)

def Maybe.fun(b: Maybe<&2, Fl.Block>) -> Maybe<&2, Nt.Fun>:
  match b:
    case Some{x}:
      Some{Sl.Block.fun(x)}
    case None{}:
      None{}

def find.map.if(hit: Bool, +b: Fl.Block, +x: Maybe<&2, Fl.Block>, +z: Maybe<&2, Nt.Fun>, e: {z == Maybe.fun(x) : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find.if(hit, Sl.Block.fun(b), _ => z) == Maybe.fun(Fl.Block.find.if(hit, b, _ => x)) : Maybe<&2, Nt.Fun>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def find.map(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> {Nt.Fun.find(Sl.Blocks.funs(bs), f) == Maybe.fun(Fl.Block.find(bs, f)) : Maybe<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Bool, Nt.Fun.is_at(Sl.Block.fun(b), f), Fl.Block.is_at(b, f), block.at(b, f)) :
        {Nt.Fun.find.if(_, Sl.Block.fun(b), _ => Nt.Fun.find(Sl.Blocks.funs(rest), f)) == Maybe.fun(Fl.Block.find.if(Fl.Block.is_at(b, f), b, _ => Fl.Block.find(rest, f))) : Maybe<&2, Nt.Fun>}
      find.map.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), Nt.Fun.find(Sl.Blocks.funs(rest), f), find.map(rest, f))

# The names of the program's own blocks
# -------------------------------------

# f is no function of the runtime
def Fn.is_own(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{u}:
      Nat.is_le(72n, u)

def own.next(h: Nt.Home, +u: Nat, l: T(Fn.is_own(Nt.Home.fn(h, u)))) -> T(Fn.is_own(Nt.Home.fn(h, 1n+u))):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.le.succ(72n, u, l)

def Name.of(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{f, _, _, _}:
      f

def at.name(b: Fl.Block, +f: Nt.Fn, h: T(Fl.Block.is_at(b, f))) -> {Name.of(b) == f : Nt.Fn}:
  match b:
    case Fl.Block{+g, _, _, _}:
      fn.eq(g, f, h)

# the block that is found has the name that is looked for
def own.if(hit: Bool, +b: Fl.Block, +rest: Maybe<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.is_at(b, f) == hit : Bool}, l: T(Fn.is_own(Name.of(b))),
  g: {Fl.Block.find.if(hit, b, _ => rest) == Some{x} : Maybe<&2, Fl.Block>}, next: {rest == Some{x} : Maybe<&2, Fl.Block>} -> T(Fn.is_own(f))) -> T(Fn.is_own(f)):
  match hit:
    case True{}:
      %at.name(b, f, e) : T(Fn.is_own(_))
      l
    case False{}:
      next(g)

def own.of(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +n: T(Fs.Blocks.are_of(bs, h, u)), +l: T(Fn.is_own(Nt.Home.fn(h, u))),
  g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> T(Fn.is_own(f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, T(Fn.is_own(f)), x, g)
    case Con{+b, +rest}:
      own.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, x, {==},
        (%Equal.sym(Nt.Fn, Name.of(b), Nt.Home.fn(h, u), at.name(b, Nt.Home.fn(h, u), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n))) : T(Fn.is_own(_)); l),
        g, e => own.of(rest, h, 1n+u, f, x, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n), own.next(h, u, l), e))

def home.own(h: Nt.Home, e: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> T(Fn.is_own(Nt.Home.fn(h, 0n))):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      e

# the first list that has the block
def own.or(m: Maybe<&2, Fl.Block>, +z: Maybe<&2, Fl.Block>, -f: Nt.Fn, +x: Fl.Block, g: {Maybe.or(&2, Fl.Block, m, z) == Some{x} : Maybe<&2, Fl.Block>},
  a: {m == Some{x} : Maybe<&2, Fl.Block>} -> T(Fn.is_own(f)), b: {z == Some{x} : Maybe<&2, Fl.Block>} -> T(Fn.is_own(f))) -> T(Fn.is_own(f)):
  match m:
    case Some{_}:
      a(g)
    case None{}:
      b(g)

def own.parts(ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +n: T(Fs.Parts.are_named(ps)), g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> T(Fn.is_own(f)):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, T(Fn.is_own(f)), x, g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      own.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f), f, x,
        (%block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
        e => own.of(bs, h, 0n, f, x, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2),
          home.own(h, K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2))), e),
        e => own.parts(rest, f, x, K.and.r(t2, Fs.Parts.are_named(rest), n), e))

# the names of p are those of its places
def Named(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Data:
  K.P2(T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), T(Fs.Parts.are_named(ps)))

def own.found(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +x: Fl.Block, g: {Fl.Block.find(Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> T(Fn.is_own(f)):
  (n, m) = named
  own.or(Fl.Block.find(st, f), Fl.Block.find(Fs.Parts.blocks(ps), f), f, x, (%block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
    e => own.of(st, Nt.Home.rt{}, Fs.Prog.start(), f, x, n, {==}, e), e => own.parts(ps, f, x, m, e))

# The blocks of the runtime
# -------------------------

# those that every program has
def Prog.rt() -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, Fl.Rt.blocks(), Fl.Rt.lists())

def prog.blocks(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Fs.Prog.blocks(Fs.Prog{st, ps}) == List.append(&2, Fl.Block, Prog.rt(), Prog.own(st, ps)) : List<&2, Fl.Block>}:
  Equal.sym(List<&2, Fl.Block>, List.append(&2, Fl.Block, Prog.rt(), Prog.own(st, ps)), Fs.Prog.blocks(Fs.Prog{st, ps}),
    K.app.assoc(Fl.Block, Fl.Rt.blocks(), Fl.Rt.lists(), Prog.own(st, ps)))

# fs has the function of each block of bs
def All.in(bs: List<&2, Fl.Block>, +fs: List<&2, Nt.Fun>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2({Nt.Fun.find(fs, Name.of(b)) == Some{Sl.Block.fun(b)} : Maybe<&2, Nt.Fun>}, All.in(rest, fs))

def in.if(hit: Bool, +b: Fl.Block, +rest: Maybe<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +fs: List<&2, Nt.Fun>, e: {Fl.Block.is_at(b, f) == hit : Bool},
  a: {Nt.Fun.find(fs, Name.of(b)) == Some{Sl.Block.fun(b)} : Maybe<&2, Nt.Fun>}, g: {Fl.Block.find.if(hit, b, _ => rest) == Some{x} : Maybe<&2, Fl.Block>},
  next: {rest == Some{x} : Maybe<&2, Fl.Block>} -> {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}:
  match hit:
    case True{}:
      %at.name(b, f, e) : {Nt.Fun.find(fs, _) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}
      %K.some.inj(Fl.Block, b, x, g) : {Nt.Fun.find(fs, Name.of(b)) == Some{Sl.Block.fun(_)} : Maybe<&2, Nt.Fun>}
      a
    case False{}:
      next(g)

def in.find(bs: List<&2, Fl.Block>, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +x: Fl.Block, all: All.in(bs, fs), g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}, x, g)
    case Con{+b, +rest}:
      (a, c) = all
      in.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, x, fs, {==}, a, g, e => in.find(rest, fs, f, x, c, e))

def rt.in(+y: Rt.Layout) -> All.in(Prog.rt(), Rt.Runtime.funs.of(y)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

def rt.none.of(+j: Nat, +y: Rt.Layout) -> {Nt.Fun.find(Rt.Runtime.funs.of(y), Nt.Fn.rt{Nat.add(72n, j)}) == None{} : Maybe<&2, Nt.Fun>}:
  {==}

def rt.none(f: Nt.Fn, +y: Rt.Layout, h: T(Fn.is_own(f))) -> {Nt.Fun.find(Rt.Runtime.funs.of(y), f) == None{} : Maybe<&2, Nt.Fun>}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(72n, u, h) : {Nt.Fun.find(Rt.Runtime.funs.of(y), Nt.Fn.rt{_}) == None{} : Maybe<&2, Nt.Fun>}
      rt.none.of(Nat.sub(u, 72n), y)

# All blocks
# ----------

def found.by(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +f: Nt.Fn, +z: Maybe<&2, Nt.Fun>,
  h: {Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Maybe.fun(Fl.Block.find(Prog.own(st, ps), f))) == z : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(Prog.funs(y, st, ps), f) == z : Maybe<&2, Nt.Fun>}:
  +r = Rt.Runtime.funs.of(y)
  +own = Sl.Blocks.funs(Prog.own(st, ps))
  %Equal.sym(List<&2, Nt.Fun>, Prog.funs(y, st, ps), List.append(&2, Nt.Fun, r, own), prog.funs(y, st, ps)) : {Nt.Fun.find(_, f) == z : Maybe<&2, Nt.Fun>}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, r, own), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), Nt.Fun.find(own, f)), fun.app(r, own, f)) :
    {_ == z : Maybe<&2, Nt.Fun>}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(own, f), Maybe.fun(Fl.Block.find(Prog.own(st, ps), f)), find.map(Prog.own(st, ps), f)) :
    {Maybe.or(&2, Nt.Fun, Nt.Fun.find(r, f), _) == z : Maybe<&2, Nt.Fun>}
  h

def found.if(m: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +x: Fl.Block,
  e: {Fl.Block.find(Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  {Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Maybe.fun(Fl.Block.find(Prog.own(st, ps), f))) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}:
  match m:
    case Some{+b}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rt.Runtime.funs.of(y), f), Some{Sl.Block.fun(b)}, in.find(Prog.rt(), Rt.Runtime.funs.of(y), f, b, rt.in(y), e)) :
        {Maybe.or(&2, Nt.Fun, _, Maybe.fun(Fl.Block.find(Prog.own(st, ps), f))) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}
      Equal.cong(Fl.Block, Maybe<&2, Nt.Fun>, c => Some{Sl.Block.fun(c)}, b, x, K.some.inj(Fl.Block, b, x, g))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rt.Runtime.funs.of(y), f), None{}, rt.none(f, y, own.found(st, ps, named, f, x, g))) :
        {Maybe.or(&2, Nt.Fun, _, Maybe.fun(Fl.Block.find(Prog.own(st, ps), f))) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}
      Equal.cong(Maybe<&2, Fl.Block>, Maybe<&2, Nt.Fun>, c => Maybe.fun(c), Fl.Block.find(Prog.own(st, ps), f), Some{x}, g)

# the function of a block of the program is in the program
def found(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +x: Fl.Block,
  g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> {Nt.Fun.find(Prog.funs(y, st, ps), f) == Some{Sl.Block.fun(x)} : Maybe<&2, Nt.Fun>}:
  found.by(y, st, ps, f, Some{Sl.Block.fun(x)}, found.if(Fl.Block.find(Prog.rt(), f), y, st, ps, named, f, x, {==},
    (%block.app(Prog.rt(), Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>};
     %prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g)))

# a jump to a block of the program finds a function that takes its words
def fun.takes(b: Bool, c: Nt.Ins, h: T(b)) -> T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(b, c))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def of.takes(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +k: Nat, h: T(Nat.is_eq(n, k))) -> T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Fun.of(m, f, n, c)}, k))):
  match m:
    case 0n:
      fun.takes(Nat.is_eq(n, k), c, h)
    case 1n+(+p):
      fun.takes(Nat.is_eq(n, k), Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}},
        Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}, h)

def gen.takes(e: Sl.Gen, +f: Nt.Fn, +n: Nat, +k: Nat, h: T(Nat.is_eq(n, k))) -> T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Gen.fun(e, f, n)}, k))):
  match e:
    case Sl.Gen{+c, +m}:
      of.takes(m, f, n, c, k, h)

def block.takes(b: Fl.Block, +m: Nat, h: T(Fs.Block.takes(Some{b}, m))) -> T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(b)}, 1n+m))):
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.takes(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n, 1n+m, h)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      K.ff(T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(Fl.Block{f, Fl.Way.fun{d}, n, c})}, 1n+m))), h)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      K.ff(T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(Fl.Block{f, Fl.Way.exp{}, n, c})}, 1n+m))), h)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      K.ff(T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c})}, 1n+m))), h)

def jump.if(b: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +m: Nat,
  e: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == b : Maybe<&2, Fl.Block>}, h: T(Fs.Block.takes(b, m))) -> T(Nt.Fun.is_in(Prog.funs(y, st, ps), f, 1n+m)):
  match b:
    case Some{+x}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Prog.funs(y, st, ps), f), Some{Sl.Block.fun(x)}, found(y, st, ps, named, f, x, e)) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, 1n+m)))
      block.takes(x, m, h)
    case None{}:
      K.ff(T(Nt.Fun.is_in(Prog.funs(y, st, ps), f, 1n+m)), h)

# LAW: a jump of a block names a function that takes its values and the frame
def jump.in(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: Named(st, ps), +f: Nt.Fn, +m: Nat,
  h: T(Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), m))) -> T(Nt.Fun.is_in(Prog.funs(y, st, ps), f, 1n+m)):
  jump.if(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), y, st, ps, named, f, m, {==}, h)
