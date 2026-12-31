# frames in time: the block of a name
# ===================================
#
# The hoisted program has a block for each name of p. It is that of p, or what the table of its home makes of it.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Drive/proofs/prog_find.bend as P
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

# Pairs
# -----

# x and y are the block f of p and of the hoisted program
def Twin(ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Bls(), +all => K.P2(Tr(H.Block.is_framed(x, Nt.Home.rt{}, all)), K.P2({x == y : Fl.Block}, Tr(H.Fn.is_rt(f))))>,
    Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => K.P2(J.Among(ps, h, all), K.P2(Tr(H.Block.is_framed(x, h, all)), K.P2({Gb.Block.hoist(x, H.Home.hoists(all)) == y : Fl.Block}, {Fl.Block.find(all, f) == Some{x} : May()})))>>>

def Twins(+ps: Pts(), +f: Nt.Fn, a: May(), b: May()) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{+x} Some{+y}:
      Twin(ps, f, x, y)
    case _ _:
      Empty

def pair.up(+q: Fs.Part, +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, h: Twin(ps, f, x, y)) -> Twin(Con{q, ps}, f, x, y):
  match q h:
    case Fs.Part{_, _} Inl{z}:
      Inl{z}
    case Fs.Part{_, _} Inr{z}:
      (+g, z1) = z
      (+all, z2) = z1
      (i, z3) = z2
      Inr{(g, (all, (Inr{i}, z3)))}

def pairs.up(+q: Fs.Part, +ps: Pts(), +f: Nt.Fn, a: May(), b: May(), h: Twins(ps, f, a, b)) -> Twins(Con{q, ps}, f, a, b):
  match a b:
    case None{} None{}:
      Unit{}
    case Some{+x} Some{+y}:
      pair.up(q, ps, f, x, y, h)
    case None{} Some{+y}:
      Empty.absurd(Twins(Con{q, ps}, f, None{}, Some{y}), h)
    case Some{+x} None{}:
      Empty.absurd(Twins(Con{q, ps}, f, Some{x}, None{}), h)

# In a home
# ---------

def hoist.name(b: Fl.Block, +t: Gb.Hoists()) -> {Jb.Name.of(Gb.Block.hoist(b, t)) == Jb.Name.of(b) : Nt.Fn}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def framed.if(z: Bool, +c: Fl.Block, +rest: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(Con{c, rest}, h, all)), e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{x} : May()}, ih: @e: {Fl.Block.find(rest, f) == Some{x} : May()} -> Tr(H.Block.is_framed(x, h, all))) -> Tr(H.Block.is_framed(x, h, all)):
  match z:
    case False{}:
      ih(e)
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : Tr(H.Block.is_framed(_, h, all))
      K.and.l(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o)

def find.framed(cs: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(cs, h, all)), +e: {Fl.Block.find(cs, f) == Some{x} : May()}) -> Tr(H.Block.is_framed(x, h, all)):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Tr(H.Block.is_framed(x, h, all)), x, e)
    case Con{+c, +rest}:
      framed.if(Fl.Block.is_at(c, f), c, rest, h, all, f, x, o, e, e2 => find.framed(rest, h, all, f, x, K.and.r(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o), e2))

def Made(a: May(), +t: Gb.Hoists()) -> May():
  match a:
    case None{}:
      None{}
    case Some{x}:
      Some{Gb.Block.hoist(x, t)}

def to.if(z: Bool, +c: Fl.Block, +t: Gb.Hoists(), +m: May(), +m2: May(), e: {m2 == Made(m, t) : May()}) -> {Fl.Block.find.if(z, Gb.Block.hoist(c, t), u => m2) == Made(Fl.Block.find.if(z, c, u => m), t) : May()}:
  match z:
    case True{}:
      {==}
    case False{}:
      e

def find.in(cs: Bls(), +t: Gb.Hoists(), +f: Nt.Fn) -> {Fl.Block.find(Gb.Blocks.hoist.in(cs, t), f) == Made(Fl.Block.find(cs, f), t) : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Jb.is.same(c, Gb.Block.hoist(c, t), f, Equal.sym(Nt.Fn, Jb.Name.of(Gb.Block.hoist(c, t)), Jb.Name.of(c), hoist.name(c, t))) : {Fl.Block.find.if(_, Gb.Block.hoist(c, t), u => Fl.Block.find(Gb.Blocks.hoist.in(rest, t), f)) == Made(Fl.Block.find.if(Fl.Block.is_at(c, f), c, u => Fl.Block.find(rest, f)), t) : May()}
      to.if(Fl.Block.is_at(c, f), c, t, Fl.Block.find(rest, f), Fl.Block.find(Gb.Blocks.hoist.in(rest, t), f), find.in(rest, t, f))

# one part, then the others
def part.or(m: May(), +g: Nt.Home, +bs: Bls(), +ps: Pts(), +f: Nt.Fn, +a: May(), +b: May(), +e: {Fl.Block.find(bs, f) == m : May()}, +o: Tr(H.Blocks.are_framed(bs, g, bs)), r: Twins(ps, f, a, b)) -> Twins(Con{Fs.Part{g, bs}, ps}, f, P.Find.or(m, a), P.Find.or(Made(m, H.Home.hoists(bs)), b)):
  match m:
    case None{}:
      pairs.up(Fs.Part{g, bs}, ps, f, a, b, r)
    case Some{+x}:
      Inr{(g, (bs, (Inl{({==}, {==})}, (find.framed(bs, g, bs, f, x, o, e), ({==}, e)))))}

def parts.pairs(ps: Pts(), +f: Nt.Fn, +o: Tr(H.Parts.are_framed(ps))) -> Twins(ps, f, Fl.Block.find(Fs.Parts.blocks(ps), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), f)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +q = {Con{Fs.Part{g, bs}, rest} : Pts()}
      +t = H.Home.hoists(bs)
      %Equal.sym(May(), Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), f), P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), P.find.append(bs, Fs.Parts.blocks(rest), f)) :
        Twins(q, f, _, Fl.Block.find(List.append(&2, Fl.Block, Gb.Blocks.hoist.in(bs, t), Fs.Parts.blocks(H.Parts.hoist(rest))), f))
      %Equal.sym(May(), Fl.Block.find(List.append(&2, Fl.Block, Gb.Blocks.hoist.in(bs, t), Fs.Parts.blocks(H.Parts.hoist(rest))), f), P.Find.or(Fl.Block.find(Gb.Blocks.hoist.in(bs, t), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), f)), P.find.append(Gb.Blocks.hoist.in(bs, t), Fs.Parts.blocks(H.Parts.hoist(rest)), f)) :
        Twins(q, f, P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), _)
      %Equal.sym(May(), Fl.Block.find(Gb.Blocks.hoist.in(bs, t), f), Made(Fl.Block.find(bs, f), t), find.in(bs, t, f)) :
        Twins(q, f, P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), P.Find.or(_, Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), f)))
      part.or(Fl.Block.find(bs, f), g, bs, rest, f, Fl.Block.find(Fs.Parts.blocks(rest), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), f), {==}, K.and.l(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o), parts.pairs(rest, f, K.and.r(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o)))

# The blocks before the parts
# ---------------------------

def Rts(cs: Bls()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest))

def rts.if(z: Bool, +c: Fl.Block, +ps: Pts(), +f: Nt.Fn, +all: Bls(), +a: May(), +b: May(), +q: {Fl.Block.is_at(c, f) == z : Bool}, +n: Tr(H.Fn.is_rt(Jb.Name.of(c))), +o: Tr(H.Block.is_framed(c, Nt.Home.rt{}, all)), r: Twins(ps, f, a, b)) -> Twins(ps, f, Fl.Block.find.if(z, c, u => a), Fl.Block.find.if(z, c, u => b)):
  match z:
    case False{}:
      r
    case True{}:
      Inl{(all, (o, ({==}, (%Jb.at.name(c, f, q) : Tr(H.Fn.is_rt(_)); n))))}

def rts.app(cs: Bls(), +xs: Bls(), +ys: Bls(), +ps: Pts(), +f: Nt.Fn, +all: Bls(), +n: Tr(Rts(cs)), +o: Tr(H.Blocks.are_framed(cs, Nt.Home.rt{}, all)), r: Twins(ps, f, Fl.Block.find(xs, f), Fl.Block.find(ys, f))) -> Twins(ps, f, Fl.Block.find(List.append(&2, Fl.Block, cs, xs), f), Fl.Block.find(List.append(&2, Fl.Block, cs, ys), f)):
  match cs:
    case Nil{}:
      r
    case Con{+c, +rest}:
      rts.if(Fl.Block.is_at(c, f), c, ps, f, all, Fl.Block.find(List.append(&2, Fl.Block, rest, xs), f), Fl.Block.find(List.append(&2, Fl.Block, rest, ys), f), {==}, K.and.l(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), K.and.l(H.Block.is_framed(c, Nt.Home.rt{}, all), H.Blocks.are_framed(rest, Nt.Home.rt{}, all), o),
        rts.app(rest, xs, ys, ps, f, all, K.and.r(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), K.and.r(H.Block.is_framed(c, Nt.Home.rt{}, all), H.Blocks.are_framed(rest, Nt.Home.rt{}, all), o), r))

def rts.of(cs: Bls(), +u: Nat, +n: Tr(Fs.Blocks.are_of(cs, Nt.Home.rt{}, u))) -> Tr(Rts(cs)):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest), (%Equal.sym(Nt.Fn, Jb.Name.of(b), Nt.Fn.rt{u}, Jb.at.name(b, Nt.Fn.rt{u}, K.and.l(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n))) : Tr(H.Fn.is_rt(_)); {==}),
        rts.of(rest, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n)))

# LAW: the blocks of p and of the hoisted program, for each name
def pairs(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +ok: Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), +o: Tr(H.Prog.is_framed(Fs.Prog{st, ps}))) -> Twins(ps, f, Fl.Block.find(H.Old(Fs.Prog{st, ps}), f), Fl.Block.find(H.New(Fs.Prog{st, ps}), f)):
  +a = Fs.Parts.blocks(ps)
  +b = Fs.Parts.blocks(H.Parts.hoist(ps))
  +a1 = List.append(&2, Fl.Block, st, a)
  +b1 = List.append(&2, Fl.Block, st, b)
  +a2 = {Con{Fl.Rt.thunk(), a1} : Bls()}
  +b2 = {Con{Fl.Rt.thunk(), b1} : Bls()}
  rts.app(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), a2), List.append(&2, Fl.Block, Fl.Rt.lists(), b2), ps, f, Nil{}, {==}, {==},
    rts.app(Fl.Rt.lists(), a2, b2, ps, f, Nil{}, {==}, {==},
      rts.app([Fl.Rt.thunk()], a1, b1, ps, f, Nil{}, {==}, {==},
        rts.app(st, a, b, ps, f, st, rts.of(st, Fs.Prog.start(), Jb.ok.start(st, ps, H.Old(Fs.Prog{st, ps}), ok)), K.and.l(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), o),
          parts.pairs(ps, f, K.and.r(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), o))))))
