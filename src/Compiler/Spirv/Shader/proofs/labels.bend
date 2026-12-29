import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ./facts.bend as F
import ./code.bend as C

# Each block is at its label
# ==========================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Blocks() -> Data:
  Tr.Tree<Sx.Block>

def With(b: Sx.Block, t: Blocks()) -> Blocks():
  match b:
    case Sx.Block{+l, ps, code, g, e}:
      Tr.Tree.set(Sx.Block, t, l, Sx.Block{l, ps, code, g, e})

def Free(m: Maybe<&2, Sx.Block>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

# whether each block has a label that none before it has
def Fresh(bs: List<&2, Sx.Block>, +t: Blocks()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Free(Tr.Tree.get(Sx.Block, t, C.Label(b))) && Fresh(rest, With(b, t))

def apart.if(b: Bool, +k: U32, +l: U32, +t: Blocks(), +x: Sx.Block, e: {U32.is_eq(k, l) == b : Bool}, h: {Tr.Tree.get(Sx.Block, t, k) == Some{x} : Maybe<&2, Sx.Block>},
  g: Yes(Free(Tr.Tree.get(Sx.Block, t, l)))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      T.clash({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Free(Tr.Tree.get(Sx.Block, t, l)), False{}, Equal.sym(Bool, Free(Tr.Tree.get(Sx.Block, t, l)), True{}, g),
        (%U.u32.eq(k, l, e) : {Free(Tr.Tree.get(Sx.Block, t, _)) == False{} : Bool};
          Equal.cong(Maybe<&2, Sx.Block>, Bool, z => Free(z), Tr.Tree.get(Sx.Block, t, k), Some{x}, h))))

# a block that is there stays
def keep(bs: List<&2, Sx.Block>, +t: Blocks(), +k: U32, +x: Sx.Block, +h: {Tr.Tree.get(Sx.Block, t, k) == Some{x} : Maybe<&2, Sx.Block>}, +g: Yes(Fresh(bs, t))) ->
  {Tr.Tree.get(Sx.Block, Ds.Blocks.by_label(bs, t), k) == Some{x} : Maybe<&2, Sx.Block>}:
  match bs:
    case Nil{}:
      h
    case Con{Sx.Block{+l, +ps, +code, +m, +e}, +rest}:
      +b : Sx.Block = Sx.Block{l, ps, code, m, e}
      +t2 = Tr.Tree.set(Sx.Block, t, l, b)
      keep(rest, t2, k, x, Equal.trans(Maybe<&2, Sx.Block>, Tr.Tree.get(Sx.Block, t2, k), Tr.Tree.get(Sx.Block, t, k), Some{x},
        T.other(Sx.Block, k, l, b, t, apart.if(U32.is_eq(k, l), k, l, t, x, {==}, h, Al.and.l(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g))), h),
        Al.and.r(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g))

def Code.blocks(c: Ln.Code) -> Blocks():
  match c:
    case Ln.Code{_, _, _, b}:
      b

def code.block(c: Ln.Code, +l: U32, +b: Sx.Block, -all: Blocks(), e: {Code.blocks(c) == all : Blocks()}, h: {Tr.Tree.get(Sx.Block, all, l) == Some{b} : Maybe<&2, Sx.Block>}) ->
  {Ln.Code.block(c, l) == Some{b} : Maybe<&2, Sx.Block>}:
  match c:
    case Ln.Code{x, base, funs, blocks}:
      %Equal.sym(Blocks(), blocks, all, e) : {Tr.Tree.get(Sx.Block, _, l) == Some{b} : Maybe<&2, Sx.Block>}
      h

# LAW: when the labels are new, each block of the list is found at its label
def placed.go(bs: List<&2, Sx.Block>, +t: Blocks(), +f: F.Fix, +all: Blocks(), +e: {all == Ds.Blocks.by_label(bs, t) : Blocks()},
  +c: {Code.blocks(F.Fix.c(f)) == all : Blocks()}, +g: Yes(Fresh(bs, t))) -> C.Placed(bs, f):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Sx.Block{+l, +ps, +code, +m, +x}, +rest}:
      +b : Sx.Block = Sx.Block{l, ps, code, m, x}
      +t2 = Tr.Tree.set(Sx.Block, t, l, b)
      +g2 = Al.and.r(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g)
      (code.block(F.Fix.c(f), l, b, all, c, (%Equal.sym(Blocks(), all, Ds.Blocks.by_label(rest, t2), e) : {Tr.Tree.get(Sx.Block, _, l) == Some{b} : Maybe<&2, Sx.Block>};
        keep(rest, t2, l, b, T.set(Sx.Block, l, b, t), g2))), placed.go(rest, t2, f, all, e, c, g2))
