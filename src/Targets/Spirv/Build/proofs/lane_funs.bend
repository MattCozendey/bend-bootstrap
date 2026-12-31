# The functions of a program for lanes
# ====================================
#
# Lane.fs of lanes_block.bend has the functions of a program alone, but for the runtime. The helpers that a block calls name no place of the layout, so they are the same (Fine of any/fine.bend);
# and each block of the program is found under its name.

import Base
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../shared/roles/proofs/any/fine.bend as Hv
import ./lane_far.bend as Fa
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_low.bend as Lw

def Funs(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Nt.Fun>:
  F.Prog.whole(Rl.Runtime.funs(y), st, ps)

# The helpers
# -----------

# the number of words and the code of the function u of the runtime. These helpers are the same for each layout
def Takes(m: Maybe<&2, Nt.Fun>) -> Nat:
  match m:
    case Some{Nt.Fun{_, n, _}}:
      n
    case None{}:
      0n

def Code(m: Maybe<&2, Nt.Fun>) -> Nt.Ins:
  match m:
    case Some{Nt.Fun{_, _, c}}:
      c
    case None{}:
      Nt.Ins.trap{}

def Found(+u: Nat) -> Maybe<&2, Nt.Fun>:
  Nt.Fun.find(Hv.Some.funs(), Nt.Fn.rt{u})

# the function u has only addresses below the first place of the layout, so Rl.Ins.at changes nothing in it
def low.same(+u: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n), +ok: {Lw.Ins.is_low(Code(Found(u)), 8n) == True{} : Bool},
  +a: {Found(u) == Some{Nt.Fun{Nt.Fn.rt{u}, Takes(Found(u)), Code(Found(u))}} : Maybe<&2, Nt.Fun>}, +b: {Some{Nt.Fun{Nt.Fn.rt{u}, Takes(Found(u)), Rl.Ins.at(Code(Found(u)), y)}} == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}) ->
  {Found(u) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}:
  Equal.trans(Maybe<&2, Nt.Fun>, Found(u), Some{Nt.Fun{Nt.Fn.rt{u}, Takes(Found(u)), Code(Found(u))}}, Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{u}), a,
    (%Lw.ins.at(Code(Found(u)), y, 8n, ok, hy) : {Some{Nt.Fun{Nt.Fn.rt{u}, Takes(Found(u)), _}} == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}; b))

def same.u74(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(74n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{74n}) : Maybe<&2, Nt.Fun>}:
  low.same(74n, y, st, ps, hy, {==}, {==}, {==})

def same.u75(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(75n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{75n}) : Maybe<&2, Nt.Fun>}:
  low.same(75n, y, st, ps, hy, {==}, {==}, {==})

def same.u76(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(76n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{76n}) : Maybe<&2, Nt.Fun>}:
  low.same(76n, y, st, ps, hy, {==}, {==}, {==})

def same.u77(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(77n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{77n}) : Maybe<&2, Nt.Fun>}:
  low.same(77n, y, st, ps, hy, {==}, {==}, {==})

def same.u79(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(79n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{79n}) : Maybe<&2, Nt.Fun>}:
  low.same(79n, y, st, ps, hy, {==}, {==}, {==})

def same.u80(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(80n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{80n}) : Maybe<&2, Nt.Fun>}:
  low.same(80n, y, st, ps, hy, {==}, {==}, {==})

def same.u82(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(82n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{82n}) : Maybe<&2, Nt.Fun>}:
  low.same(82n, y, st, ps, hy, {==}, {==}, {==})

def same.u84(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(84n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{84n}) : Maybe<&2, Nt.Fun>}:
  low.same(84n, y, st, ps, hy, {==}, {==}, {==})

def same.u90(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(90n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{90n}) : Maybe<&2, Nt.Fun>}:
  low.same(90n, y, st, ps, hy, {==}, {==}, {==})

def same.u91(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(91n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{91n}) : Maybe<&2, Nt.Fun>}:
  low.same(91n, y, st, ps, hy, {==}, {==}, {==})

def same.u99(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(99n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{99n}) : Maybe<&2, Nt.Fun>}:
  low.same(99n, y, st, ps, hy, {==}, {==}, {==})

def same.u100(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(100n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{100n}) : Maybe<&2, Nt.Fun>}:
  low.same(100n, y, st, ps, hy, {==}, {==}, {==})

def same.u102(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(102n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{102n}) : Maybe<&2, Nt.Fun>}:
  low.same(102n, y, st, ps, hy, {==}, {==}, {==})

def same.u105(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(105n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{105n}) : Maybe<&2, Nt.Fun>}:
  low.same(105n, y, st, ps, hy, {==}, {==}, {==})

def same.u106(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(106n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{106n}) : Maybe<&2, Nt.Fun>}:
  low.same(106n, y, st, ps, hy, {==}, {==}, {==})

def same.u109(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(109n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{109n}) : Maybe<&2, Nt.Fun>}:
  low.same(109n, y, st, ps, hy, {==}, {==}, {==})

def same.u110(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> {Found(110n) == Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{110n}) : Maybe<&2, Nt.Fun>}:
  low.same(110n, y, st, ps, hy, {==}, {==}, {==})

def output(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> Hv.Output(Funs(y, st, ps)):
  (Do.Con.code(), (Do.Last.code(), (Equal.sym(Maybe<&2, Nt.Fun>, Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Rt.Ctor(Rt.L(0n), Hv.Read(Do.Con.code(), Do.Last.code()))}}, Nt.Fun.find(Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.output()}), low.same(Rt.Rt.output(), y, st, ps, hy, {==}, {==}, {==})), Inl{{==}})))

# FACT: the helpers of a block are the same in a program for lanes
def fine(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +hy: Lw.High(y, 8n)) -> Hv.Fine(Funs(y, st, ps)):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), ((same.u74(y, st, ps, hy), {==}), ((same.u75(y, st, ps, hy), {==}), ((same.u76(y, st, ps, hy), {==}), ((same.u77(y, st, ps, hy), {==}), (({==}, {==}), ((same.u79(y, st, ps, hy), {==}), ((same.u80(y, st, ps, hy), {==}), (({==}, {==}), ((same.u82(y, st, ps, hy), {==}), (({==}, {==}), ((same.u84(y, st, ps, hy), {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), ((same.u90(y, st, ps, hy), {==}), ((same.u91(y, st, ps, hy), {==}), (({==}, {==}), ((same.u99(y, st, ps, hy), {==}), ((same.u100(y, st, ps, hy), {==}), ((same.u102(y, st, ps, hy), {==}), (({==}, {==}), ((same.u105(y, st, ps, hy), {==}), ((same.u106(y, st, ps, hy), {==}), (({==}, {==}), (({==}, {==}), ((same.u109(y, st, ps, hy), {==}), ((same.u110(y, st, ps, hy), {==}), Unit{})))))))))))))))))))))))))))))))))))))))))), output(y, st, ps, hy))

# The blocks of the runtime
# -------------------------

def rt.in(+y: Rt.Layout) -> F.All.in(F.Prog.rt(), Rl.Runtime.funs(y)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

# The names of a program
# ----------------------
#
# The runtime of a lane has the functions Rl.Back.fn, whose numbers are from 4100 on. So the program may have only as many blocks for its start as there are numbers before them

def Few(+st: List<&2, Fl.Block>) -> Data:
  Gc.Le(Nat.add(Fs.Prog.start(), List.length(&2, Fl.Block, st)), Rl.Back.fn(0n))

def is_low(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{+u}:
      Nat.is_le(Nu.n127(), u) && Nat.is_lt(u, Rl.Back.fn(0n))

def low.if(hit: Bool, +b: Fl.Block, +rest: Maybe<&2, Fl.Block>, +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.is_at(b, f) == hit : Bool}, l: F.T(is_low(F.Name.of(b))),
  g: {Fl.Block.find.if(hit, b, _ => rest) == Some{x} : Maybe<&2, Fl.Block>}, next: {rest == Some{x} : Maybe<&2, Fl.Block>} -> F.T(is_low(f))) -> F.T(is_low(f)):
  match hit:
    case True{}:
      %F.at.name(b, f, e) : F.T(is_low(_))
      l
    case False{}:
      next(g)

def low.st(bs: List<&2, Fl.Block>, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Fs.Blocks.are_of(bs, Nt.Home.rt{}, u)), +lo: Gc.Le(Nu.n127(), u), +hi: Gc.Le(Nat.add(u, List.length(&2, Fl.Block, bs)), Rl.Back.fn(0n)),
  g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(is_low(f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, F.T(is_low(f)), x, g)
    case Con{+b, +rest}:
      +hi2 = {(%K.add.succ(u, List.length(&2, Fl.Block, rest)) : Gc.Le(_, Rl.Back.fn(0n)); hi) : Gc.Le(Nat.add(1n+u, List.length(&2, Fl.Block, rest)), Rl.Back.fn(0n))}
      low.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, x, {==},
        (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Fn.rt{u}, F.at.name(b, Nt.Fn.rt{u}, K.and.l(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n))) : F.T(is_low(_));
          K.and.i(Nat.is_le(Nu.n127(), u), Nat.is_lt(u, Rl.Back.fn(0n)), lo, K.le.lt(u, Rl.Back.fn(0n), K.le.trans(1n+u, Nat.add(1n+u, List.length(&2, Fl.Block, rest)), Rl.Back.fn(0n), K.le.add(1n+u, List.length(&2, Fl.Block, rest)), hi2)))),
        g, e => low.st(rest, 1n+u, f, x, K.and.r(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n), K.le.succ(Nu.n127(), u, lo), hi2, e))

def home.low(h: Nt.Home, +u: Nat, e: F.T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> F.T(is_low(Nt.Home.fn(h, u))):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff(F.T(is_low(Nt.Fn.rt{u})), e)

def low.home(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Fs.Blocks.are_of(bs, h, u)), +nr: F.T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))),
  g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(is_low(f)):
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, F.T(is_low(f)), x, g)
    case Con{+b, +rest}:
      low.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), f, x, {==},
        (%Equal.sym(Nt.Fn, F.Name.of(b), Nt.Home.fn(h, u), F.at.name(b, Nt.Home.fn(h, u), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n))) : F.T(is_low(_)); home.low(h, u, nr)),
        g, e => low.home(rest, h, 1n+u, f, x, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), n), nr, e))

def low.or(m: Maybe<&2, Fl.Block>, +z: Maybe<&2, Fl.Block>, -f: Nt.Fn, +x: Fl.Block, g: {Maybe.or(&2, Fl.Block, m, z) == Some{x} : Maybe<&2, Fl.Block>},
  a: {m == Some{x} : Maybe<&2, Fl.Block>} -> F.T(is_low(f)), b: {z == Some{x} : Maybe<&2, Fl.Block>} -> F.T(is_low(f))) -> F.T(is_low(f)):
  match m:
    case Some{_}:
      a(g)
    case None{}:
      b(g)

def low.parts(ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +n: F.T(Fs.Parts.are_named(ps)), g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(is_low(f)):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, F.T(is_low(f)), x, g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, h))
      +t2 = t1 && Fs.Blocks.are_of(bs, h, 0n)
      +n2 = K.and.l(t2, Fs.Parts.are_named(rest), n)
      low.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f), f, x,
        (%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
        e => low.home(bs, h, 0n, f, x, K.and.r(t1, Fs.Blocks.are_of(bs, h, 0n), n2), K.and.l(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, h)), K.and.l(t1, Fs.Blocks.are_of(bs, h, 0n), n2)), e),
        e => low.parts(rest, f, x, K.and.r(t2, Fs.Parts.are_named(rest), n), e))

def low.found(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), +few: Few(st), +f: Nt.Fn, +x: Fl.Block, g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> F.T(is_low(f)):
  (n, m) = named
  low.or(Fl.Block.find(st, f), Fl.Block.find(Fs.Parts.blocks(ps), f), f, x, (%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g),
    e => low.st(st, Fs.Prog.start(), f, x, n, {==}, few, e), e => low.parts(ps, f, x, m, e))

# No function of the runtime has such a name
# ------------------------------------------

def eq.swap(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.swap(p, q)

def back.none(n: Nat, +i: Nat, +u: Nat, +l: Gc.Le(1n+u, Rl.Back.fn(i))) -> {Nt.Fun.find(Rl.Funs.back(n, i), Nt.Fn.rt{u}) == None{} : Maybe<&2, Nt.Fun>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Bool, Nat.is_eq(Rl.Back.fn(i), u), False{}, Equal.trans(Bool, Nat.is_eq(Rl.Back.fn(i), u), Nat.is_eq(u, Rl.Back.fn(i)), False{}, eq.swap(Rl.Back.fn(i), u), K.lt.ne(u, Rl.Back.fn(i), K.le.lt(u, Rl.Back.fn(i), l)))) :
        {Nt.Fun.find.if(_, Nt.Fun{Nt.Fn.rt{Rl.Back.fn(i)}, 2n, Nt.Ins.goto{Rt.L(1n), Rt.Exp.loads(i, Rt.L(0n), 0n)}}, _ => Nt.Fun.find(Rl.Funs.back(p, 1n+i), Nt.Fn.rt{u})) == None{} : Maybe<&2, Nt.Fun>}
      back.none(p, 1n+i, u, K.le.succ(1n+u, Rl.Back.fn(i), l))

def rt.none.of(+j: Nat, +y: Rt.Layout, +l: Gc.Le(1n+Nat.add(Nu.n127(), j), Rl.Back.fn(0n))) -> {Nt.Fun.find(Rl.Runtime.funs(y), Nt.Fn.rt{Nat.add(Nu.n127(), j)}) == None{} : Maybe<&2, Nt.Fun>}:
  back.none(41n, 0n, Nat.add(Nu.n127(), j), l)

def rt.none(f: Nt.Fn, +y: Rt.Layout, +h: F.T(is_low(f))) -> {Nt.Fun.find(Rl.Runtime.funs(y), f) == None{} : Maybe<&2, Nt.Fun>}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      +a = K.and.l(Nat.is_le(Nu.n127(), u), Nat.is_lt(u, Rl.Back.fn(0n)), h)
      +b = K.lt.le(u, Rl.Back.fn(0n), K.and.r(Nat.is_le(Nu.n127(), u), Nat.is_lt(u, Rl.Back.fn(0n)), h))
      +e = {K.le.sub(Nu.n127(), u, a) : {Nat.add(Nu.n127(), Nat.sub(u, Nu.n127())) == u : Nat}}
      %e : {Nt.Fun.find(Rl.Runtime.funs(y), Nt.Fn.rt{_}) == None{} : Maybe<&2, Nt.Fun>}
      rt.none.of(Nat.sub(u, Nu.n127()), y, (%Equal.sym(Nat, Nat.add(Nu.n127(), Nat.sub(u, Nu.n127())), u, e) : Gc.Le(1n+_, Rl.Back.fn(0n)); b))

# The blocks of the program
# -------------------------

def Blocks(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Fs.Prog{st, ps})

def own.got(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, named: F.Named(st, ps), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(F.Prog.own(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Fo.Got(Blocks(st, ps), Nt.Fun.find(Fo.Own.funs(st, ps), f), x):
  (+a, +n) = named
  Fo.own.got(st, ps, a, n, f, x, g)

# as Fo.found.if, for one name
def found.if(m: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +few: Few(st), +f: Nt.Fn, +x: Fl.Block,
  +e: {Fl.Block.find(F.Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Fo.Got(Blocks(st, ps), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f)), x):
  match m:
    case Some{+b}:
      Fo.got.or(Blocks(st, ps), Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f), x,
        (Sl.Block.fun(x), (F.in.find(F.Prog.rt(), Rl.Runtime.funs(y), f, x, rt.in(y), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(F.Prog.rt(), f), Some{b}, Some{x}, e, g)), Inl{{==}})))
    case None{}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rl.Runtime.funs(y), f), None{}, rt.none(f, y, low.found(st, ps, named, few, f, x, g))) : Fo.Got(Blocks(st, ps), Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(Fo.Own.funs(st, ps), f)), x)
      own.got(st, ps, named, f, x, g)

# FACT: the function of a block is in a program for lanes
def found(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +named: F.Named(st, ps), +few: Few(st), +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(Blocks(st, ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Fo.Got(Blocks(st, ps), Nt.Fun.find(Funs(y, st, ps), f), x):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Funs(y, st, ps), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(Rl.Runtime.funs(y), f), Nt.Fun.find(Fo.Own.funs(st, ps), f)), Fo.funs.find(Rl.Runtime.funs(y), Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), f)) :
    Fo.Got(Blocks(st, ps), _, x)
  found.if(Fl.Block.find(F.Prog.rt(), f), y, st, ps, named, few, f, x, {==},
    (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>};
     %F.prog.blocks(st, ps) : {Fl.Block.find(_, f) == Some{x} : Maybe<&2, Fl.Block>}; g))

# The functions that the collector calls
# --------------------------------------

def collector(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +some: Gc.Le(1n, Rt.Layout.grow(y))) -> Fa.Has(y, Funs(y, st, ps)):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))), some)
