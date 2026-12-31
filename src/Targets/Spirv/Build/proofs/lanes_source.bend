# The bodies of a program for many lanes, as the link says them for its source
# ============================================================================
#
# Fun.here of ../../Link/proofs/layout.bend puts a mark on each jump to a function of a def, in the body of a def of a program with marks. ../group.bend does it for the
# functions of the homes. So these are the same bodies.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Build/program.bend as Bp
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lab
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/layout.bend as Ly
import ../group.bend as Bg
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, Cd.Body>

# in the body of a function of a def the jumps have marks
def on(g: Nt.Fn, +ms: Re.Marks(), +h: Nt.Home, o: T(Lh.Of(g, h)), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> T(Re.Marks.on(Con{Re.Mark.at{g}, ms})):
  match g h:
    case Nt.Fn.def{_, _, _} _:
      {==}
    case Nt.Fn.rt{_} Nt.Home.rt{}:
      K.ff(T(Re.Marks.on(Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms})), r)
    case Nt.Fn.rt{_} Nt.Home.def{_, _}:
      K.ff(T(Re.Marks.on(Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms})), o)

def instrs(xs: List<&2, Cd.Instr>, +n: Re.Nums, +e: T(Re.Marks.on(Re.Nums.marks(n)))) -> {Bg.Instrs.mark(xs) == Re.Instrs.here(n, xs) : List<&2, Cd.Instr>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Instr{+o, +x, +y, +a, +d}, +rest}:
      %Equal.sym(Bool, Re.Marks.on(Re.Nums.marks(n)), True{}, e) : {Con{Cd.Instr{Bg.Op.to(o, d, True{}), x, y, a, d}, Bg.Instrs.mark(rest)} == Con{Cd.Instr{Bg.Op.to(o, d, _), x, y, a, d}, Re.Instrs.here(n, rest)} : List<&2, Cd.Instr>}
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, z => Con{Cd.Instr{Bg.Op.to(o, d, True{}), x, y, a, d}, z}, Bg.Instrs.mark(rest), Re.Instrs.here(n, rest), instrs(rest, n, e))

def out(o: Cd.Out, +n: Re.Nums, +e: T(Re.Marks.on(Re.Nums.marks(n)))) -> {Bg.Out.mark(o) == Re.Out.here(n, o) : Cd.Out}:
  match o:
    case Cd.Out{+k, +top, +xs}:
      Equal.cong(List<&2, Cd.Instr>, Cd.Out, z => Cd.Out{k, top, z}, Bg.Instrs.mark(xs), Re.Instrs.here(n, xs), instrs(xs, n, e))

def fun(f: Nt.Fun, +ps: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), +h: Nt.Home, o: T(Lh.Of(Lh.Fun.name(f), h)), r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Bg.Fun.body(f) == Ly.Fun.here(Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}}, f) : Cd.Body}:
  match f:
    case Nt.Fun{+g, +k, +c}:
      +i = Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})
      +n = {Re.Nums{ps, ls, Con{Re.Mark.at{g}, ms}} : Re.Nums}
      Equal.cong(Cd.Out, Cd.Body, z => Cd.Out.body(z, g, k), Bg.Out.mark(i), Re.Out.here(n, i), out(i, n, on(g, ms, h, o, r)))

def funs(fs: List<&2, Nt.Fun>, +rs: Bs(), +ps: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), +h: Nt.Home, +o: T(Lh.Funs.are_of(fs, h)), +r: T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) ->
  {List.append(&2, Cd.Body, Bg.Funs.bodies(fs), rs) == Ly.Funs.here(Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}}, fs, rs) : Bs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +n = {Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
      %fun(f, ps, ls, x, ms, h, K.and.l(Lh.Of(Lh.Fun.name(f), h), Lh.Funs.are_of(rest, h), o), r) : {Con{Bg.Fun.body(f), List.append(&2, Cd.Body, Bg.Funs.bodies(rest), rs)} == Con{_, Ly.Funs.here(n, rest, rs)} : Bs()}
      Equal.cong(Bs(), Bs(), z => Con{Bg.Fun.body(f), z}, List.append(&2, Cd.Body, Bg.Funs.bodies(rest), rs), Ly.Funs.here(n, rest, rs), funs(rest, rs, ps, ls, x, ms, h, K.and.r(Lh.Of(Lh.Fun.name(f), h), Lh.Funs.are_of(rest, h), o), r))

# the parts of the homes, each with its functions and the new ones
def Parts.both(ps: List<&2, Fs.Part>) -> List<&2, Nt.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Nt.Part{h, Lh.Funs.both(Sl.Home.blocks(~Tune.limits(), bs))}, Parts.both(rest)}

def both.of(+bs: List<&2, Fl.Block>, +h: Nt.Home, +o: T(Fs.Blocks.are_of(bs, h, 0n))) -> T(Lh.Funs.are_of(Lh.Funs.both(Sl.Home.blocks(~Tune.limits(), bs)), h)):
  +cs = Sl.Home.blocks(~Tune.limits(), bs)
  +c = Lh.home.blocks(bs, h, 0n, o)
  Lh.funs.app(Sl.Blocks.sel(cs), Sl.Blocks.each(Lh.Added(cs)), h, Lh.if.of(Sl.Blocks.are_open(cs), cs, h, c), Lh.each.of(Lh.Added(cs), h, Lh.news.of(cs, Bg.Blocks.hoists(cs), h, c)))

# LEMMA: the bodies of the homes, and then rs, are those that the link says for these parts
def parts(ps: List<&2, Fs.Part>, +rs: Bs(), +pl: Pl.Places, +ls: Lab.Labels, +x: Nt.Fn, +ms: Re.Marks(), +n: T(Fs.Parts.are_named(ps))) -> {Lb.Homes.plain(Lh.Homes.of(ps, rs)) == Ly.Parts.here(Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}}, Parts.both(ps), rs) : Bs()}:
  match ps:
    case Nil{}:
      Lh.app.nil(rs)
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Sl.Home.blocks(~Tune.limits(), bs)
      +m = {Re.Nums{pl, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
      %parts(rest, rs, pl, ls, x, ms, Jb.named.rest(h, bs, rest, n)) : {List.append(&2, Cd.Body, Bg.Funs.bodies(Lh.Funs.both(cs)), Lb.Homes.plain(Lh.Homes.of(rest, rs))) == Ly.Funs.here(m, Lh.Funs.both(cs), _) : Bs()}
      funs(Lh.Funs.both(cs), Lb.Homes.plain(Lh.Homes.of(rest, rs)), pl, ls, x, ms, h, both.of(bs, h, Jb.named.of(h, bs, rest, n)), Jb.named.rt(h, bs, rest, n))
