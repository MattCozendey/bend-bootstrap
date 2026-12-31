# The bodies of the lane compiler name what the functions name
# ============================================================
#
# code_names.bend says it for the bodies of ../impl.bend. The marks, the flags and the new versions of ../group.bend take no name away.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../Code/impl.bend as Cd
import ../impl.bend as Bui
import ../group.bend as Bg
import ./code_names.bend as Cn

def Bs() -> Data:
  List<&2, Cd.Body>

def Ws() -> Data:
  List<&2, Cd.Word32>

def Forks() -> Data:
  Bt.BitTree<Fk.Entry>

# marks
def instrs.mark(xs: List<&2, Cd.Instr>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Instrs.has(xs, s, k))) -> Boo.True(Cn.Instrs.has(Bg.Instrs.mark(xs), s, k)):
  match xs:
    case Nil{}:
      h
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +a = Cn.Instr.has(Cd.Instr{o, x, y, e, d}, s, k)
      Boo.or.case(a, Cn.Instrs.has(rest, s, k), Boo.True(Bool.or(a, Cn.Instrs.has(Bg.Instrs.mark(rest), s, k))), h,
        i => Boo.or.l(a, Cn.Instrs.has(Bg.Instrs.mark(rest), s, k), i), r => Boo.or.r(a, Cn.Instrs.has(Bg.Instrs.mark(rest), s, k), instrs.mark(rest, s, k, r)))

def out.mark(o: Cd.Out, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Out.has(o, s, k))) -> Boo.True(Cn.Out.has(Bg.Out.mark(o), s, k)):
  match o:
    case Cd.Out{_, _, +xs}:
      instrs.mark(xs, s, k, h)

def fun.body(f: Nt.Fun, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Fun.has(f, s, k))) -> Boo.True(Cn.Body.has(Bg.Fun.body(f), s, k)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      Cn.out.body.has(Bg.Out.mark(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})), g, n, s, k, out.mark(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), s, k, Cn.ins.code.has(c, n, Cd.Out{0, n, Nil{}}, s, k, h)))

def funs.bodies(fs: List<&2, Nt.Fun>, +es: List<&2, Nt.Fun>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Funs.has(fs, s, k))) -> Boo.True(Cn.Bodies.has(Bg.Funs.bodies(List.append(&2, Nt.Fun, fs, es)), s, k)):
  match fs:
    case Nil{}:
      K.ff(Boo.True(Cn.Bodies.has(Bg.Funs.bodies(es), s, k)), h)
    case Con{+f, +rest}:
      +a = Cn.Body.has(Bg.Fun.body(f), s, k)
      +b = Cn.Bodies.has(Bg.Funs.bodies(List.append(&2, Nt.Fun, rest, es)), s, k)
      Boo.or.case(Fun.Fun.has(f, s, k), Fun.Funs.has(rest, s, k), Boo.True(Bool.or(a, b)), h, i => Boo.or.l(a, b, fun.body(f, s, k, i)), r => Boo.or.r(a, b, funs.bodies(rest, es, s, k, r)))

# flags
def two(+a: Cd.Word32, +b: Cd.Word32, +xs: Ws(), +ys: Ws(), +s: Nt.Side, +k: Fun.Name(), e: {Cn.Ws.has(xs, s, k) == Cn.Ws.has(ys, s, k) : Bool}) -> {Cn.Ws.has(Con{a, Con{b, xs}}, s, k) == Cn.Ws.has(Con{a, Con{b, ys}}, s, k) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(Cn.W32.has(a, s, k), Bool.or(Cn.W32.has(b, s, k), z)), Cn.Ws.has(xs, s, k), Cn.Ws.has(ys, s, k), e)

def words.flags(ws: Ws(), +t: Forks(), +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +s: Nt.Side, +k: Fun.Name()) -> {Cn.Ws.has(Bg.Words.flags(ws, t, u, gs), s, k) == Cn.Ws.has(ws, s, k) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      {==}
    case Con{Cd.Word32.k{+x}, Nil{}}:
      {==}
    case Con{Cd.Word32.label{+x}, Nil{}}:
      {==}
    case Con{Cd.Word32.high{+x, +v}, Nil{}}:
      {==}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{+x}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.k{x}, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{+x}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.label{x}, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{+x, +v}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.high{x, v}, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{+g}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.fn{g}, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.k{+x}, Con{+b, +rest}}:
      two(Cd.Word32.k{x}, b, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.label{+x}, Con{+b, +rest}}:
      two(Cd.Word32.label{x}, b, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))
    case Con{Cd.Word32.high{+x, +v}, Con{+b, +rest}}:
      two(Cd.Word32.high{x, v}, b, Bg.Words.flags(rest, t, u, gs), rest, s, k, words.flags(rest, t, u, gs, s, k))

def body.flags(ws: Ws(), +t: Forks(), +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Ws.has(ws, s, k))) -> Boo.True(Cn.Ws.has(Bg.Body.flags(ws, t, u, gs), s, k)):
  match ws:
    case Nil{}:
      h
    case Con{+n, +rest}:
      %Equal.sym(Bool, Cn.Ws.has(Bg.Words.flags(rest, t, u, gs), s, k), Cn.Ws.has(rest, s, k), words.flags(rest, t, u, gs, s, k)) : Boo.True(Bool.or(Cn.W32.has(n, s, k), _))
      h

def bodies.flags(bs: Bs(), +t: Forks(), +u: Bg.Loud(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Bodies.has(bs, s, k))) -> Boo.True(Cn.Bodies.has(Bg.Bodies.flags(bs, t, u), s, k)):
  match bs:
    case Nil{}:
      h
    case Con{Cd.Body{+f, +top, +n, +ws}, +rest}:
      +a = Cn.Ws.has(Bg.Body.flags(ws, t, u, Fk.Frames.first(t, f)), s, k)
      +b = Cn.Bodies.has(Bg.Bodies.flags(rest, t, u), s, k)
      Boo.or.case(Cn.Ws.has(ws, s, k), Cn.Bodies.has(rest, s, k), Boo.True(Bool.or(a, b)), h, i => Boo.or.l(a, b, body.flags(ws, t, u, Fk.Frames.first(t, f), s, k, i)), r => Boo.or.r(a, b, bodies.flags(rest, t, u, s, k, r)))

# new versions
def words.left(ws: Ws(), +f: Nt.Fn, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Ws.has(ws, s, k))) -> Boo.True(Cn.Ws.has(Bg.Words.left(ws, f), s, k)):
  match ws:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +a = Cn.W32.has(n, s, k)
      +b = Cn.W32.has(Cd.Word32.fn{Bg.Fn.early(f)}, s, k)
      Boo.or.case(a, Cn.Ws.has(rest, s, k), Boo.True(Bool.or(a, Bool.or(b, Cn.Ws.has(rest, s, k)))), h, i => Boo.or.l(a, Bool.or(b, Cn.Ws.has(rest, s, k)), i), r => Boo.or.r(a, Bool.or(b, Cn.Ws.has(rest, s, k)), Boo.or.r(b, Cn.Ws.has(rest, s, k), r)))

def body.left(z: Bool, b: Cd.Body, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Body.has(b, s, k))) -> Boo.True(Cn.Body.has(Bg.Body.left(z, b), s, k)):
  match z b:
    case True{} Cd.Body{+f, _, _, +ws}:
      words.left(ws, f, s, k, h)
    case False{} Cd.Body{_, _, _, _}:
      h

def bodies.left(bs: Bs(), +t: Bg.Loud(), +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Cn.Bodies.has(bs, s, k))) -> Boo.True(Cn.Bodies.has(Bg.Bodies.left(bs, t), s, k)):
  match bs:
    case Nil{}:
      h
    case Con{Cd.Body{+f, +top, +n, +ws}, +rest}:
      +z = Bg.Loud.is(Bt.BitTree.get32(Nt.Fn, t, U32.from_nat(Sl.Fn.num(f))), f)
      +a = Cn.Body.has(Bg.Body.left(z, Cd.Body{f, top, n, ws}), s, k)
      +b = Cn.Bodies.has(Bg.Bodies.left(rest, t), s, k)
      Boo.or.case(Cn.Ws.has(ws, s, k), Cn.Bodies.has(rest, s, k), Boo.True(Bool.or(a, b)), h, i => Boo.or.l(a, b, body.left(z, Cd.Body{f, top, n, ws}, s, k, i)), r => Boo.or.r(a, b, bodies.left(rest, t, s, k, r)))

def obj.in(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Funs.has(Sl.Blocks.sel(bs), s, k))) -> Boo.True(Cn.Bodies.has(Bg.Obj.of.blocks(bs), s, k)):
  +t = Bg.Blocks.hoists(bs)
  +es = Bg.Blocks.early(bs, t)
  +all = List.append(&2, Fl.Block, bs, es)
  bodies.left(Bg.Obj.of.in(bs, es), Bg.Blocks.left(bs, t, Bt.BitTree.none{}), s, k,
    bodies.flags(Bg.Funs.bodies(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(es))), Fk.Frames.index(all, Bt.BitTree.none{}), Bg.Blocks.loud(all, Bt.BitTree.none{}), s, k,
      funs.bodies(Sl.Blocks.sel(bs), Sl.Blocks.each(es), s, k, h)))

# FACT: the object of the blocks bs names each home of a def that their functions name
def obj(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k))) -> Boo.True(Bp.Homes.has(Bui.Bodies.homes(Bg.Obj.of(bs)), Nt.Home.def{s, k})):
  Cn.bodies.homes.has(Bg.Obj.of(bs), s, k, obj.in(Sl.Home.blocks(~Tune.limits(), bs), s, k, h))

def names.if(a: Bool, b: Bool, -x: Bool, f: Boo.True(b) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(Bool.and(a, b)), x)):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      f({==})

# as ../../../shared/proofs/walk_prog.bend asks for it
def names(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name()) -> Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(Sl.Home.funs(~Tune.limits(), bs), s, k), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k))), Bp.Homes.has(Bui.Bodies.homes(Bg.Obj.of(bs)), Nt.Home.def{s, k}))):
  names.if(Fun.Funs.are_apart(Sl.Home.funs(~Tune.limits(), bs), s, k), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Bp.Homes.has(Bui.Bodies.homes(Bg.Obj.of(bs)), Nt.Home.def{s, k}), h => obj(bs, s, k, h))
