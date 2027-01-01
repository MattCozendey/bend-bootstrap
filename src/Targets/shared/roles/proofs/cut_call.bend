# The cuts of a helper
# ====================
#
# As cut_real.bend, for the cuts that give the value of a call (End.call). FACT from: each of them comes from a frame of a block of the program, and its block takes the values
# of this frame as a function. FACT found: the blocks of the role have it under its name.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../cut.bend as Cu
import ./cut_real.bend as Cr
import ./home_found.bend as Hf
import ./more_run.bend as M

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# where the cut comes from: the block of f has the code c, whose cut is the code of the block of the cut
def From(+bs: M.Bs(), x: Cu.Cut) -> Data:
  match x:
    case Cu.Cut{+f, +n, _, Fl.Block{_, +w, +l, +r}}:
      A.Ex(Fl.Code, c => K.P2({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>},
        K.P2({Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{r} : Maybe<&2, Fl.Code>}, K.P2({w == Fl.Way.fun{False{}} : Fl.Way}, {l == n : Nat}))))

def Maybe.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs()) -> Data:
  match z:
    case Some{x}:
      From(bs, x)
    case None{}:
      Unit

def when.from(z: Maybe<&2, Fl.Code>, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +q: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == z : Maybe<&2, Fl.Code>}) ->
  Maybe.from(Cu.Cut.when(z, f, n, c, g, Cu.End.call{}), bs):
  match z:
    case Some{+r}:
      (c, (h, (q, ({==}, {==}))))
    case None{}:
      Unit{}

def of.from(few: Bool, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}) -> Maybe.from(Cu.Cut.of(few, f, n, c, g, Cu.End.call{}), bs):
  match few:
    case True{}:
      when.from(Cu.Code.cut(c, n, [0n], Cu.End.call{}), bs, f, n, c, g, h, {==})
    case False{}:
      Unit{}

def block.from(b: Fl.Block, +bs: M.Bs(), +g: Nt.Fn, h: Hf.Found(bs, b)) -> Maybe.from(Cu.Block.cut(b, g, Cu.End.call{}), bs):
  match b h:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c} +h:
      of.from(Nat.is_le(n, 31n), bs, f, n, c, g, h)
    case Fl.Block{_, Fl.Way.run{}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _} _:
      Unit{}

def add.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs(), +x: Cu.Cut, +u: Nat, more: Nat -> Cr.Cuts(), a: Maybe.from(z, bs), h: Cr.Is.in(Cu.Cuts.add(z, u, more), x), ih: @+v: Nat -> Cr.Is.in(more(v), x) -> From(bs, x)) -> From(bs, x):
  match z h:
    case None{} h:
      ih(u)(h)
    case Some{+y} Inl{e}:
      %e : From(bs, _)
      a
    case Some{+y} Inr{h}:
      ih(1n+u)(h)

def blocks.from(cs: List<&2, Fl.Block>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Hf.Founds(cs, bs), h: Cr.Is.in(Cu.Blocks.cuts(cs, u, Cu.End.call{}), x)) -> From(bs, x):
  match cs f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{+b, +rest} Tuple{a, +g}:
      add.from(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), Cu.End.call{}), bs, x, u, v => Cu.Blocks.cuts(rest, v, Cu.End.call{}), block.from(b, bs, Nt.Home.fn(Cu.Home.cuts(), u), a), h, +v => i => blocks.from(rest, bs, v, x, g, i))

def parts.from(ps: List<&2, Fs.Part>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Cr.Parts.found(ps, bs), h: Cr.Is.in(Cu.Parts.cuts(ps, u, Cu.End.call{}), x)) -> From(bs, x):
  match ps f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{Fs.Part{+g, +cs}, +rest} Tuple{+a, +b}:
      +ds = {Cu.Blocks.cuts(cs, u, Cu.End.call{}) : Cr.Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, ds), u)
      Cr.alt(Cr.Is.in(ds, x), Cr.Is.in(Cu.Parts.cuts(rest, w, Cu.End.call{}), x), From(bs, x), Cr.in.app(ds, Cu.Parts.cuts(rest, w, Cu.End.call{}), x, h), i => blocks.from(cs, bs, u, x, a, i), i => parts.from(rest, bs, w, x, b, i))

# FACT
def from(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +x: Cu.Cut, h: Cr.Is.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), x)) -> From(J.Raw(Fs.Prog{st, ps}), x):
  parts.from(ps, J.Raw(Fs.Prog{st, ps}), 0n, x, Cr.parts.found(ps, Nil{}, st, ok), h)

def Cut.block(x: Cu.Cut) -> Fl.Block:
  match x:
    case Cu.Cut{_, _, _, b}:
      b

# FACT
def found(cs: Cr.Cuts(), +bs: M.Bs(), +x: Cu.Cut, f: Hf.Founds(Cu.Cuts.blocks(cs), bs), h: Cr.Is.in(cs, x)) -> Hf.Found(bs, Cut.block(x)):
  match cs f h:
    case Nil{} _ h:
      Empty.absurd(Hf.Found(bs, Cut.block(x)), h)
    case Con{Cu.Cut{+g, +n, +m, +b}, +rest} Tuple{+a, +r} Inl{e}:
      %e : Hf.Found(bs, Cut.block(_))
      a
    case Con{Cu.Cut{+g, +n, +m, +b}, +rest} Tuple{+a, +r} Inr{i}:
      found(rest, bs, x, r, i)
