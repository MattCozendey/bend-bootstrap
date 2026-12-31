# The homes of a program for many lanes, each with its own bodies
# ===============================================================
#
# lanes_bodies.bend asks that each home is there once, with bodies of its own. So it is for the homes of a program, and for the runtime
# with the start behind them, which have empty tables: no header of theirs gets a flag.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../impl.bend as Bui
import ../group.bend as Bg
import ./lanes_bodies.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lab
import ../../Link/proofs/layout.bend as Ly

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Bs() -> Data:
  List<&2, Cd.Body>

def Of(f: Nt.Fn, h: Nt.Home) -> Bool:
  Nt.Home.is_eq(Bp.Fn.home(f), h)

# Names of functions
# ------------------

def Fun.name(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{g, _, _}:
      g

def Funs.are_of(fs: Funs(), +h: Nt.Home) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Bool.and(Of(Fun.name(f), h), Funs.are_of(rest, h))

def of.name(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> {Fun.name(Sl.Fun.of(m, f, n, c)) == f : Nt.Fn}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def gen.name(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> {Fun.name(Sl.Gen.fun(g, f, n)) == f : Nt.Fn}:
  match g:
    case Sl.Gen{+c, +m}:
      of.name(m, f, n, c)

def block.name(b: Fl.Block) -> {Fun.name(Sl.Block.fun(b)) == Jb.Name.of(b) : Nt.Fn}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.name(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.name(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.name(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.name(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n)

def fast.name(b: Fl.Block) -> {Fun.name(Sl.Fun.fast(b)) == Jb.Name.of(b) : Nt.Fn}:
  match b:
    case Fl.Block{+f, _, +n, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      gen.name(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n)

def walk.name(t: Sl.Walk, +b: Fl.Block) -> {Fun.name(Sl.Fun.walk(t, b)) == Jb.Name.of(b) : Nt.Fn}:
  match t:
    case Sl.Walk.new{_, _}:
      fast.name(b)
    case Sl.Walk.size{_, _}:
      block.name(b)
    case Sl.Walk.get{_, _}:
      block.name(b)
    case Sl.Walk.set{_, _}:
      block.name(b)
    case Sl.Walk.none{}:
      block.name(b)

# Names of blocks
# ---------------

def Blocks.are_of(bs: Bls(), +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h))

def home.fn(h: Nt.Home, +u: Nat) -> T(Of(Nt.Home.fn(h, u), h)):
  match h:
    case Nt.Home.def{+s, +k}:
      Same.home.refl(Nt.Home.def{s, k})
    case Nt.Home.rt{}:
      {==}

def blocks.of(bs: Bls(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(bs, h, u))) -> T(Blocks.are_of(bs, h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h),
        (%Equal.sym(Nt.Fn, Jb.Name.of(b), Nt.Home.fn(h, u), Jb.at.name(b, Nt.Home.fn(h, u), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o))) : T(Of(_, h)); home.fn(h, u)),
        blocks.of(rest, h, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o)))

def walk.of(bs: Bls(), +g: Nt.Home, +all: Bls(), +h: Nt.Home, +o: T(Blocks.are_of(bs, h))) -> T(Funs.are_of(Sl.Funs.walk(bs, g, all), h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Sl.Fun.walk(Sl.Walk.of(g, all, b), b)
      K.and.i(Of(Fun.name(f), h), Funs.are_of(Sl.Funs.walk(rest, g, all), h), (%Equal.sym(Nt.Fn, Fun.name(f), Jb.Name.of(b), walk.name(Sl.Walk.of(g, all, b), b)) : T(Of(_, h)); K.and.l(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o)),
        walk.of(rest, g, all, h, K.and.r(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o)))

def each.of(bs: Bls(), +h: Nt.Home, +o: T(Blocks.are_of(bs, h))) -> T(Funs.are_of(Sl.Blocks.each(bs), h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Of(Fun.name(Sl.Block.fun(b)), h), Funs.are_of(Sl.Blocks.each(rest), h), (%Equal.sym(Nt.Fn, Fun.name(Sl.Block.fun(b)), Jb.Name.of(b), block.name(b)) : T(Of(_, h)); K.and.l(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o)),
        each.of(rest, h, K.and.r(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o)))

def if.of(open: Bool, +bs: Bls(), +h: Nt.Home, +o: T(Blocks.are_of(bs, h))) -> T(Funs.are_of(Sl.Funs.if(open, bs), h)):
  match open:
    case True{}:
      walk.of(bs, Sl.Blocks.home(bs), bs, h, o)
    case False{}:
      each.of(bs, h, o)

# the new blocks of a home are of it
def early.of(f: Nt.Fn, +h: Nt.Home) -> {Of(Bg.Fn.early(f), h) == Of(f, h) : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

def hoist.of(b: Fl.Block, +t: Bg.Hoists(), +h: Nt.Home, o: T(Of(Jb.Name.of(b), h))) -> T(Of(Jb.Name.of(Bg.Block.hoist(b, t)), h)):
  match b:
    case Fl.Block{+f, _, _, _}:
      Equal.trans(Bool, Of(Bg.Fn.early(f), h), Of(f, h), True{}, early.of(f, h), o)

def add.of(e: Bg.Early, +b: Fl.Block, +t: Bg.Hoists(), +r: Bls(), +h: Nt.Home, o: T(Of(Jb.Name.of(b), h)), i: T(Blocks.are_of(r, h))) -> T(Blocks.are_of(Bg.Blocks.add(e, b, t, r), h)):
  match e:
    case Bg.Early.none{}:
      i
    case Bg.Early.frame{}:
      K.and.i(Of(Jb.Name.of(Bg.Block.hoist(b, t)), h), Blocks.are_of(r, h), hoist.of(b, t, h, o), i)
    case Bg.Early.block{}:
      K.and.i(Of(Jb.Name.of(Bg.Block.hoist(b, t)), h), Blocks.are_of(r, h), hoist.of(b, t, h, o), i)

def news.of(bs: Bls(), +t: Bg.Hoists(), +h: Nt.Home, +o: T(Blocks.are_of(bs, h))) -> T(Blocks.are_of(Bg.Blocks.early(bs, t), h)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      add.of(Bg.Block.early(b, t), b, t, Bg.Blocks.early(rest, t), h, K.and.l(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o), news.of(rest, t, h, K.and.r(Of(Jb.Name.of(b), h), Blocks.are_of(rest, h), o)))

def home.blocks(+bs: Bls(), +h: Nt.Home, +u: Nat, +o: T(Fs.Blocks.are_of(bs, h, u))) -> T(Blocks.are_of(Sl.Home.blocks(~Tune.limits(), bs), h)):
  blocks.of(Sl.Home.blocks(~Tune.limits(), bs), h, u, Be.home.of(Sl.Home.joined(~Tune.limits(), bs), h, u, Jn.open.of(~Tune.limits(), Sl.Blocks.are_open(bs), bs, h, u, o)))

# Bodies
# ------

def funs.app(fs: Funs(), +gs: Funs(), +h: Nt.Home, +a: T(Funs.are_of(fs, h)), +b: T(Funs.are_of(gs, h))) -> T(Funs.are_of(List.append(&2, Nt.Fun, fs, gs), h)):
  match fs:
    case Nil{}:
      b
    case Con{+f, +rest}:
      K.and.i(Of(Fun.name(f), h), Funs.are_of(List.append(&2, Nt.Fun, rest, gs), h), K.and.l(Of(Fun.name(f), h), Funs.are_of(rest, h), a), funs.app(rest, gs, h, K.and.r(Of(Fun.name(f), h), Funs.are_of(rest, h), a), b))

def out.of(o: Cd.Out, +f: Nt.Fn, +n: Nat, +bs: Bs(), +h: Nt.Home, a: T(Of(f, h)), b: T(Lb.Bodies.are_of(bs, h))) -> T(Lb.Bodies.are_of(Con{Cd.Out.body(o, f, n), bs}, h)):
  match o:
    case Cd.Out{_, _, _}:
      K.and.i(Of(f, h), Lb.Bodies.are_of(bs, h), a, b)

def fun.of(f: Nt.Fun, +bs: Bs(), +h: Nt.Home, a: T(Of(Fun.name(f), h)), b: T(Lb.Bodies.are_of(bs, h))) -> T(Lb.Bodies.are_of(Con{Bg.Fun.body(f), bs}, h)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.of(Bg.Out.mark(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})), g, n, bs, h, a, b)

def bodies.of(fs: Funs(), +h: Nt.Home, +a: T(Funs.are_of(fs, h))) -> T(Lb.Bodies.are_of(Bg.Funs.bodies(fs), h)):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      fun.of(f, Bg.Funs.bodies(rest), h, K.and.l(Of(Fun.name(f), h), Funs.are_of(rest, h), a), bodies.of(rest, h, K.and.r(Of(Fun.name(f), h), Funs.are_of(rest, h), a)))

def plain.fun(f: Nt.Fun, +bs: Bs(), +h: Nt.Home, a: T(Of(Fun.name(f), h)), b: T(Lb.Bodies.are_of(bs, h))) -> T(Lb.Bodies.are_of(Con{Cd.Fun.body(f), bs}, h)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.of(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, bs, h, a, b)

def plain.of(fs: Funs(), +r: Bs(), +h: Nt.Home, +a: T(Funs.are_of(fs, h)), +b: T(Lb.Bodies.are_of(r, h))) -> T(Lb.Bodies.are_of(Bui.Funs.bodies(fs, r), h)):
  match fs:
    case Nil{}:
      b
    case Con{+f, +rest}:
      plain.fun(f, Bui.Funs.bodies(rest, r), h, K.and.l(Of(Fun.name(f), h), Funs.are_of(rest, h), a), plain.of(rest, r, h, K.and.r(Of(Fun.name(f), h), Funs.are_of(rest, h), a), b))

# The homes of a program
# ----------------------

def Added(+cs: Bls()) -> Bls():
  Bg.Blocks.early(cs, Bg.Blocks.hoists(cs))

# the functions of the blocks cs of a home, with the new ones
def Funs.both(+cs: Bls()) -> Funs():
  List.append(&2, Nt.Fun, Sl.Blocks.sel(cs), Sl.Blocks.each(Added(cs)))

def Tables(+cs: Bls()) -> Bls():
  List.append(&2, Fl.Block, cs, Added(cs))

def Home.of(+h: Nt.Home, +cs: Bls()) -> Lb.Home:
  Lb.Home{h, Bg.Funs.bodies(Funs.both(cs)), Fk.Frames.index(Tables(cs), Bt.BitTree.none{}), Bg.Blocks.loud(Tables(cs), Bt.BitTree.none{})}

# rs: the bodies of the runtime and of the start
def Homes.of(ps: List<&2, Fs.Part>, +rs: Bs()) -> List<&2, Lb.Home>:
  match ps:
    case Nil{}:
      [Lb.Home{Nt.Home.rt{}, rs, Bt.BitTree.none{}, Bt.BitTree.none{}}]
    case Con{Fs.Part{+h, +bs}, rest}:
      Con{Home.of(h, Sl.Home.blocks(~Tune.limits(), bs)), Homes.of(rest, rs)}

def have.of(ps: List<&2, Fs.Part>, +rs: Bs(), +g: Nt.Home, +n: {Fs.Parts.has(ps, g) == False{} : Bool}, +r: {Nt.Home.is_eq(Nt.Home.rt{}, g) == False{} : Bool}) -> {Lb.Homes.have(Homes.of(ps, rs), g) == False{} : Bool}:
  match ps:
    case Nil{}:
      %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.rt{}, g), False{}, r) : {Bool.or(_, False{}) == False{} : Bool}
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +p = Lb.or.false(Nt.Home.is_eq(h, g), Fs.Parts.has(rest, g), n)
      %Equal.sym(Bool, Nt.Home.is_eq(h, g), False{}, K.p2.fst({Nt.Home.is_eq(h, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, p)) : {Bool.or(_, Lb.Homes.have(Homes.of(rest, rs), g)) == False{} : Bool}
      have.of(rest, rs, g, K.p2.snd({Nt.Home.is_eq(h, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, p), r)

def home.own(+cs: Bls(), +h: Nt.Home, +o: T(Blocks.are_of(cs, h))) -> T(Lb.Bodies.are_of(Bg.Funs.bodies(Funs.both(cs)), h)):
  bodies.of(Funs.both(cs), h, funs.app(Sl.Blocks.sel(cs), Sl.Blocks.each(Added(cs)), h, if.of(Sl.Blocks.are_open(cs), cs, h, o), each.of(Added(cs), h, news.of(cs, Bg.Blocks.hoists(cs), h, o))))

def not.i(b: Bool, h: {b == False{} : Bool}) -> T(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(T(False{}), h)

# LEMMA: each home is there once, with its own bodies
def once(ps: List<&2, Fs.Part>, +rs: Bs(), +n: T(Fs.Parts.are_named(ps)), +r: T(Lb.Bodies.are_of(rs, Nt.Home.rt{}))) -> T(Lb.Homes.are_once(Homes.of(ps, rs))):
  match ps:
    case Nil{}:
      K.and.i(Lb.Bodies.are_of(rs, Nt.Home.rt{}), True{}, r, {==})
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Sl.Home.blocks(~Tune.limits(), bs)
      +hs = Homes.of(rest, rs)
      +e = {K.not.t(Nt.Home.is_eq(h, Nt.Home.rt{}), Jb.named.rt(h, bs, rest, n)) : {Nt.Home.is_eq(h, Nt.Home.rt{}) == False{} : Bool}}
      K.and.i(Lb.Bodies.are_of(Bg.Funs.bodies(Funs.both(cs)), h), Bool.and(Bool.not(Lb.Homes.have(hs, h)), Lb.Homes.are_once(hs)), home.own(cs, h, home.blocks(bs, h, 0n, Jb.named.of(h, bs, rest, n))),
        K.and.i(Bool.not(Lb.Homes.have(hs, h)), Lb.Homes.are_once(hs), not.i(Lb.Homes.have(hs, h), have.of(rest, rs, h, Jb.named.new(h, bs, rest, n), Lb.ne.sym(Nt.Home.is_eq(Nt.Home.rt{}, h), Nt.Home.rt{}, h, {==}, e))), once(rest, rs, Jb.named.rest(h, bs, rest, n), r)))

# The objects, before the marks of the new versions
# -------------------------------------------------

def none.loud(+f: Nt.Fn, +u: Bg.Loud()) -> {Lb.Flags(Bt.BitTree.none{}, u, Nil{}, f) == 0 : U32}:
  %Equal.sym(Maybe<&2, Fk.Entry>, Bt.BitTree.get32(Fk.Entry, Bt.BitTree.none{}, U32.from_nat(Sl.Fn.num(f))), None{}, Btp.get32.none(Fk.Entry, U32.from_nat(Sl.Fn.num(f)))) :
    {Re.Bits(Bool.and(Bg.Entry.is_some(Fk.Entry.at(f, _)), Bg.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(f))), f)), False{}) == 0 : U32}
  {==}

def Ws() -> Data:
  List<&2, Cd.Word32>

def No.forks() -> Bt.BitTree<Fk.Entry>:
  Bt.BitTree.none{}

def No.loud() -> Bg.Loud():
  Bt.BitTree.none{}

def two(+a: Cd.Word32, +b: Cd.Word32, +xs: Ws(), +ys: Ws(), e: {xs == ys : Ws()}) -> {Con{a, Con{b, xs}} == Con{a, Con{b, ys}} : Ws()}:
  Equal.cong(Ws(), Ws(), z => Con{a, Con{b, z}}, xs, ys, e)

def or.none(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, w, Word.zero(32n)), w, Wd.or.zero(32n, w))

def picked(z: Bool, +x: U32) -> {Bool.pick(U32, z, U32.or(x, 0), x) == x : U32}:
  match z:
    case True{}:
      or.none(x)
    case False{}:
      {==}

def head.stays(+f: Nt.Fn, +x: U32) -> {Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, Lb.Flags(No.forks(), No.loud(), Nil{}, f)), x) == x : U32}:
  %Equal.sym(U32, Lb.Flags(No.forks(), No.loud(), Nil{}, f), 0, none.loud(f, No.loud())) : {Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, _), x) == x : U32}
  picked(Bg.High.is_frame(x), x)

def words.stay(ws: Ws()) -> {Bg.Words.flags(ws, No.forks(), No.loud(), Nil{}) == ws : Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      {==}
    case Con{Cd.Word32.k{+x}, Nil{}}:
      {==}
    case Con{Cd.Word32.label{+k}, Nil{}}:
      {==}
    case Con{Cd.Word32.high{+k, +v}, Nil{}}:
      {==}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{+x}, +rest}}:
      %Equal.sym(U32, Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, Lb.Flags(No.forks(), No.loud(), Nil{}, f)), x), x, head.stays(f, x)) : {Con{Cd.Word32.fn{f}, Con{Cd.Word32.k{_}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{})}} == Con{Cd.Word32.fn{f}, Con{Cd.Word32.k{x}, rest}} : Ws()}
      two(Cd.Word32.fn{f}, Cd.Word32.k{x}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{+k}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.label{k}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{+k, +v}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.high{k, v}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{+g}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.fn{g}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.k{+x}, Con{+b, +rest}}:
      two(Cd.Word32.k{x}, b, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.label{+k}, Con{+b, +rest}}:
      two(Cd.Word32.label{k}, b, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))
    case Con{Cd.Word32.high{+k, +v}, Con{+b, +rest}}:
      two(Cd.Word32.high{k, v}, b, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))

def body.stays(ws: Ws()) -> {Bg.Body.flags(ws, No.forks(), No.loud(), Nil{}) == ws : Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      Equal.cong(Ws(), Ws(), z => Con{n, z}, Bg.Words.flags(rest, No.forks(), No.loud(), Nil{}), rest, words.stay(rest))

def first.none(+f: Nt.Fn) -> {Fk.Frames.first(No.forks(), f) == Nil{} : List<&2, Nc.Rejoin>}:
  %Equal.sym(Maybe<&2, Fk.Entry>, Bt.BitTree.get32(Fk.Entry, No.forks(), U32.from_nat(Sl.Fn.num(f))), None{}, Btp.get32.none(Fk.Entry, U32.from_nat(Sl.Fn.num(f)))) : {Fk.Entry.first(Fk.Entry.at(f, _)) == Nil{} : List<&2, Nc.Rejoin>}
  {==}

# LEMMA: the bodies of the runtime and of the start get no flags
def stay(bs: Bs()) -> {Bg.Bodies.flags(bs, No.forks(), No.loud()) == bs : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, +top, +n, +ws}, +rest}:
      %Equal.sym(List<&2, Nc.Rejoin>, Fk.Frames.first(No.forks(), f), Nil{}, first.none(f)) : {Con{Cd.Body{f, top, n, Bg.Body.flags(ws, No.forks(), No.loud(), _)}, Bg.Bodies.flags(rest, No.forks(), No.loud())} == Con{Cd.Body{f, top, n, ws}, rest} : Bs()}
      %Equal.sym(Ws(), Bg.Body.flags(ws, No.forks(), No.loud(), Nil{}), ws, body.stays(ws)) : {Con{Cd.Body{f, top, n, _}, Bg.Bodies.flags(rest, No.forks(), No.loud())} == Con{Cd.Body{f, top, n, ws}, rest} : Bs()}
      Equal.cong(Bs(), Bs(), z => Con{Cd.Body{f, top, n, ws}, z}, Bg.Bodies.flags(rest, No.forks(), No.loud()), rest, stay(rest))

# the objects of the parts ps, but for the first instruction of a block that has a new version, and then rs
def Parts.flags(ps: List<&2, Fs.Part>, rs: Bs()) -> Bs():
  match ps:
    case Nil{}:
      rs
    case Con{Fs.Part{_, +bs}, rest}:
      +cs = Sl.Home.blocks(~Tune.limits(), bs)
      List.append(&2, Cd.Body, Bg.Obj.of.in(cs, Added(cs)), Parts.flags(rest, rs))

def app.nil(xs: Bs()) -> {List.append(&2, Cd.Body, xs, Nil{}) == xs : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bs(), Bs(), z => Con{x, z}, List.append(&2, Cd.Body, rest, Nil{}), rest, app.nil(rest))

def flags.of(ps: List<&2, Fs.Part>, +rs: Bs()) -> {Parts.flags(ps, rs) == Lb.Homes.flags(Homes.of(ps, rs)) : Bs()}:
  match ps:
    case Nil{}:
      Equal.sym(Bs(), List.append(&2, Cd.Body, Bg.Bodies.flags(rs, No.forks(), No.loud()), Nil{}), rs, Equal.trans(Bs(), List.append(&2, Cd.Body, Bg.Bodies.flags(rs, No.forks(), No.loud()), Nil{}), Bg.Bodies.flags(rs, No.forks(), No.loud()), rs, app.nil(Bg.Bodies.flags(rs, No.forks(), No.loud())), stay(rs)))
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Sl.Home.blocks(~Tune.limits(), bs)
      Equal.cong(Bs(), Bs(), z => List.append(&2, Cd.Body, Bg.Obj.of.in(cs, Added(cs)), z), Parts.flags(rest, rs), Lb.Homes.flags(Homes.of(rest, rs)), flags.of(rest, rs))

# LAW: these bodies are those that the marks of the whole program give (Bodies.at of ../../Link/proofs/layout.bend)
def program(+ps: List<&2, Fs.Part>, +rs: Bs(), +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +n: T(Fs.Parts.are_named(ps)), +r: T(Lb.Bodies.are_of(rs, Nt.Home.rt{}))) ->
  {Parts.flags(ps, rs) == Ly.Bodies.at(Re.Nums{pl, ls, Con{Re.Mark.at{x}, Lb.Homes.marks(Homes.of(ps, rs))}}, Lb.Homes.plain(Homes.of(ps, rs))) : Bs()}:
  Equal.trans(Bs(), Parts.flags(ps, rs), Lb.Homes.flags(Homes.of(ps, rs)), Ly.Bodies.at(Re.Nums{pl, ls, Con{Re.Mark.at{x}, Lb.Homes.marks(Homes.of(ps, rs))}}, Lb.Homes.plain(Homes.of(ps, rs))), flags.of(ps, rs),
    Lb.program(Homes.of(ps, rs), pl, ls, x, once(ps, rs, n, r)))
